module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Copies.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology
namespace Canvas

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev slice (C : Canvas) (P : ι → Pencil) (a : ι → ℚ) (i : ι) (t : ℝ) :=
  C.window P a i (Rows.rows C t)

abbrev blade (C : Canvas) (P : ι → Pencil) (a : ι → ℚ) (i : ι) (t : ℝ)
    (x : (P i).Point) : Mat (C.coords P a) (C.slice P a i t) :=
  fun n => matrix P a i x n 0 (rows t n)

variable {C D : Canvas} {P : ι → Pencil} {a : ι → ℚ} {i : ι} {x : (P i).Point} {s p q : Pole} {t : ℝ}

theorem blade_kernel [(P i).IsArith] (hx : (P i).GoodPoint x C.F)
    (hp : p.Valid C.F) (hq : q.Valid C.F)
    (h : MatBound (C.scale ι) C.F (q-p) (C.blade P a i t x)) :
    (C.jetScore P a p i x).level t =
      kernelSubobject (roomMap _ _ C.F p q (C.blade P a i t x)) := by
  rw [jetScore_level hp hx]
  apply JetTest.jetCut hp
  exact jetTest_kernel hp hq h (Eventually.of_forall fun _ _ => vanish_matrix ..)

theorem blade_bound [(P i).IsArith] (a : ι → ℚ) (t)
    (hx : (P i).GoodPoint x C.F) :
    ∃ p : Pole, (∀ L, p.Valid L) ∧ MatBound (C.scale ι) C.F p (C.blade P a i t x) := by
  obtain ⟨q,hq,-,hm⟩ := matrix_bound a hx t⁺
  obtain ⟨p,hp,-,he⟩ := q.exists_valid_envelope
  have hd : q ≤ p := by
    rintro (v|z)
    · exact he v
    · rw [hq.1 z,(hp C.F).1 z]
  exact ⟨p, hp, (hm (.rows _ _) le_rfl (fun _ => 0)).mono hd⟩

/-- An additive assembly compatible with blades. -/
structure Carry (R : Copies (C.scale ι) (D.scale κ)) (s : Pole)
    (f : ι → κ) (Q : κ → Pencil) (a : ι → ℚ) (b : κ → ℚ) where
  le : C.F ≤ D.F
  valid : s.Valid D.F
  width : s.width = 0
  vol : volume a⁺ / C.c * R.factor = volume b⁺ / D.c
  move : R.Move (C.coords (Q ∘ f) a) (D.coords Q b)
  safe {p : Pole} : p.Valid C.F → move.Safe C.F p D.F (p+s)
  faithful : move.Faithful C.F
  blade (i : ι) (t : ℝ) :
    ∃ o : R.Move (C.slice (Q ∘ f) a i t) (D.slice Q b (f i) t),
    (∀ {p : Pole}, p.Valid C.F → o.Safe C.F p D.F (p+s)) ∧ o.Faithful C.F ∧
    ∀ x n z, o n (fun j => (C.blade (Q ∘ f) a i t x n).mulVec (z j)) =
      (D.blade Q b (f i) t x n).mulVec (move n z)

namespace Carry

variable {R : Copies (C.scale ι) (D.scale κ)} {f : ι → κ} {Q : κ → Pencil} {b : κ → ℚ}
variable (A : Carry R s f Q a b)

theorem iso (hp : p.Valid C.F) : IsIso (A.move.arrow C.F p D.F (p+s)) := by
  have := (A.safe hp).mono A.faithful
  apply isIso_of_mono_of_len_le
  rw [R.len_obj,len_obj,len_obj,Pole.width_add,A.width,add_zero,← A.vol]
  exact le_of_eq (by ring)

def transfer (hp : p.Valid C.F) : Transfer (C.obj (Q ∘ f) a p) (D.obj Q b (p+s)) :=
  letI := A.iso hp
  R.transfer (asIso (A.move.arrow C.F p D.F (p+s)))

theorem pin (hp : p.Valid C.F) {d : Pole} (hd : d.Valid C.F) (hn : 0 < d) (t) :
    (A.transfer hp).cut ((pinScore (C.coords (Q ∘ f) a) C.F p d).level t) =
    (pinScore (D.coords Q b) D.F (p+s) d).level t := by
  let q := p - t⁺ • d
  have hq : q.Valid C.F := hp.sub (hd.smul _)
  have h : q ≤ p := depress_le p hn.le t
  rw [pinScore_level hp hd hn, pinScore_level (A.safe hp).output (hd.mono A.le) hn,
    show p+s-t⁺ • d = q+s by dsimp [q]; abel]
  exact (A.transfer hp).cut_image _ _ (A.transfer hq).iso.hom
    ((A.safe hq).incl (A.safe hp) h (add_le_add_left h _))

theorem map (hp : p.Valid C.F) : Score.IsMap (A.transfer hp).cut :=
  let T := A.transfer hp
  .of_continuous T.monotone_cut T.continuous_cut T.cut_bot T.cut_top

variable [∀ j, (Q j).IsArith]

theorem jet (hp : p.Valid C.F) (i : ι) (t : ℝ)
    {x : (Q (f i)).Point} (hx : (Q (f i)).GoodPoint x C.F) :
    (A.transfer hp).cut ((C.jetScore (Q ∘ f) a p i x).level t) =
      (D.jetScore Q b (p+s) (f i) x).level t := by
  have : ((Q ∘ f) i).IsArith := by dsimp; infer_instance
  have hy := hx.mono A.le
  obtain ⟨d,hd,hdm⟩ := blade_bound (P := Q ∘ f) (i := i) a t hx
  obtain ⟨e,he,hem⟩ := blade_bound b t hy
  let q := p + (d ⊔ e)
  have hq : q.Valid C.F := hp.add ((hd _).sup (he _))
  have hl : d ≤ q-p := by rw [add_sub_cancel_left]; exact le_sup_left
  have hr : e ≤ q+s-(p+s) := by rw [add_sub_add_right_eq_sub,add_sub_cancel_left]; exact le_sup_right
  obtain ⟨o,ho,hf,hm⟩ := A.blade i t
  rw [blade_kernel (P := Q ∘ f) (i := i) hx hp hq (hdm.mono hl),
      blade_kernel hy (A.safe hp).output (A.safe hq).output (hem.mono hr)]
  let a' : (A.transfer hp).func.obj (room (C.slice (Q ∘ f) a i t) C.F q) ⟶
      room (D.slice Q b (f i) t) D.F (q+s) := o.arrow C.F q D.F (q+s)
  have : Mono a' := (ho hq).mono hf
  exact (A.transfer hp).cut_kernel _ _ a'
    ((A.safe hp).square (ho hq) (hdm.mono hl) (hem.mono hr) (hm x))

theorem marker (hp : p.Valid C.F) (m : Marker (Q ∘ f)) (hm : m.AtLevel C.F) :
    (C.mark (Q ∘ f) a p m).map _ (A.map hp) =
      D.mark Q b (p+s) (Marker.map f (fun _ => rfl) m) := by
  cases m with
  | jet i x =>
    apply Score.ext; intro t; rw [Score.level_map]
    exact A.jet hp i t hm
  | pin d =>
    simp only [Marker.map,mark]
    by_cases h : d.IsPin ∧ 0 < d
    · apply Score.ext; intro t; rw [Score.level_map]
      exact A.pin hp ⟨h.1,hm h⟩ h.2 t
    · rw [pinScore_eq_zero h,pinScore_eq_zero h,Score.map_zero]

include A in
theorem size_eval (hp : p.Valid C.F) (e : Term (Marker (Q ∘ f)))
    (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t : ℝ) :
    size (((e.rename (Marker.map f (fun _ => rfl))).eval (D.mark Q b (p+s))).level t) =
      size ((e.eval (C.mark (Q ∘ f) a p)).level t) * R.factor := by
  let T := A.transfer hp
  have hs :
      (e.eval (C.mark (Q ∘ f) a p)).map _ (A.map hp) =
      (e.rename (Marker.map f (fun _ => rfl))).eval (D.mark Q b (p+s)) := by
    rw [e.map_eval _ _ _ T.cut_inf T.cut_sup, e.eval_rename]
    exact e.eval_congr fun m hm => A.marker hp m (he m hm)
  rw [← hs,Score.level_map]
  exact T.size_cut _

end Carry

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
