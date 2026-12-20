module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Core
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Pair
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Piece

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α]


open Real (exp)

variable {K : Type} [Field K] {v : K →+* Cp p}
variable {c : Config S K α}

variable {z : Sensor K α}

private def lens (S : Scene) (hz : 0 < z.size) : Duo S.Site where
  lo := ⟨S.core z.plus, -(z.size * z.band.a)⟩
  hi := ⟨S.core z.minus, z.size * z.band.b⟩
  ok := .inl ((neg_neg_of_pos (mul_pos hz z.band.pos)).trans (mul_pos hz z.band.pos'))

omit [Finite α] [Nonempty α] in
private lemma raw_lens (hz : 0 < z.size) :
    raw v (Config.sensor (S:=S) z) = mask p (lens S hz).tool (fun i => v (z.read i)) := by
  rw [raw,Duo.mask_scope]
  congr 1; funext i
  have lo : i.warm (lens S hz).lo = Aero.front S i.t z := by
    simp [State.warm,lens,Aero.front,neg_div]
  have hi : i.warm (lens S hz).hi = Aero.rear S i.t z := rfl
  rw [State.pulse,lo,hi,Aero.Inner.raw_sensor]; rfl

omit [Finite α] [Nonempty α] in
private lemma lens_free (hz : 0 < z.size) (mem : z ∈ c.sensors) :
    Free (mask p (lens S hz).tool (fun i => v (z.read i))) (raw v c) := by
  classical
  -- Isolate the sensor (as in RankCircuits.Virtual.Sensor).
  let d : Config S K α := ⟨c.records,c.sensors.erase z⟩
  have e : c = Config.sensor z + d := by
    ext1 <;> simp [d]
    rw [Multiset.cons_erase mem]
  have add (a b : Config S K α) : raw v (a+b) = raw v a + raw v b := by
    simp only [raw,map_add,← pack_add]
  rw [e,add,raw_lens hz]
  exact (free_refl _).more _

private lemma axis (F : Frame S) (x : ℝ) : F.site (x • F.H) = S.core x :=
  (homeView F x rfl).here

variable (s : Sat (Store.root (raw v c)))

lemma earth_wall (x : ℝ) (F : Frame S) (y : F.M) (f : α → Cp p)
    (hx : c.Holds (S.core x) f) (hy : c.Holds (Scene.shift x (F.site y)) f)
    (hf : ∀ i, ‖f i‖ ≤ 1) {U} (h : IsCell U) (b : ℝ) (hb : ∀ q ∈ U, b ≤ ⟪y,q⟫) :
    (earth s x).N ((Word.leaf f).cut F U h) ≤ exp (-b) := by
  have e : F.site (y+x • F.H) = Scene.shift x (F.site y) := F.apt.site_shift y x
  rw [← e] at hy
  have tap := (raw_held hy).tap s (a:=0) (by simpa)
  exact Sat.Reads.tap_proj (homeView F x rfl) (s.symbol_reads _ (raw_held hx)) h tap (by simpa)

-- Evaluable at x from crossing decomposition.
omit [Finite α] [Nonempty α] in
private lemma bridge {x y w : ℝ} (F : Frame S) (hw : x < w) (hy : y < x) {l r : s.R}
    (h : s.Eval (S.core x) (l+r))
    (hl : s.Eval (S.core y) l)
    (hr : s.Eval (S.core w) r) :
    s.Eval (S.core x) l ∧ s.Eval (S.core x) r := by
  rw [← axis F] at h ⊢
  apply h.both (d := -F.H) (sub_pos.mpr hy) (sub_pos.mpr hw)
  · rwa [smul_neg, ← sub_eq_add_neg, ← sub_smul, sub_sub_cancel, axis]
  · rwa [neg_neg, ← add_smul, add_sub_cancel, axis]

lemma earth_sensor (mem : z ∈ c.sensors)
    {x} (hx : x ∈ Set.Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
    (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Set.Ioo i.a i.b, t ≤ z.tent x r) :
    (earth s x).N ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤
      exp (-t) := by
  have hz : 0 < z.size := by
    have h := hx.1.trans hx.2
    unfold Sensor.minus Sensor.plus at h
    linarith
  let f := fun j => v (z.read j)
  have read := s.symbol_reads (core S x) (f:=f) (raw_held (hr.comp (fun a => v a)))
  obtain ⟨l,r,e,tl,tr⟩ := (lens S hz).split s (z:=f) (lens_free hz mem)
  change s.val f = l + r at e
  rw [e] at read
  change s.Tapped (flat (S.core z.minus) (z.size*z.band.b)) l at tl
  change s.Tapped (flat (S.core z.plus) (-(z.size*z.band.a))) r at tr
  obtain ⟨el,er⟩ := bridge s F hx.2 hx.1 read.eval tl.eval tr.eval
  rw [← axis F] at tl tr

  let val : s.R → (earth s x).M.A := fun a => s.dense (core S x) (s.den (S.core x) a)
  have rl : s.Reads (core S x) l (val l) := ⟨el,rfl⟩
  have rr : s.Reads (core S x) r (val r) := ⟨er,rfl⟩
  have eq : (earth s x).x.val f = val l + val r := read.eq.symm.trans (rl.add rr).eq
  change ‖(earth s x).M.act.e F (F.slab i) ((earth s x).x.val f)‖ ≤ _
  rw [eq,map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · refine Sat.Reads.tap_proj (homeView F x rfl) rl (F.slab_cell i) tl fun q hq => ?_
    have hb := (ht _ ((F.mem_slab i q).mp hq)).trans (min_le_right ..)
    rw [← sub_smul,real_inner_smul_left,F.inner_H]; linarith
  · refine Sat.Reads.tap_proj (homeView F x rfl) rr (F.slab_cell i) tr fun q hq => ?_
    have hb := (ht _ ((F.mem_slab i q).mp hq)).trans (min_le_left ..)
    rw [← sub_smul,real_inner_smul_left,F.inner_H]; linarith

lemma earth_theory : Virtual.Theory v c 0 (fun x => (earth s x).N) where
  model := earth_model s
  transport := earth_transport s
  wall := earth_wall s
  test h := by simp at h
  sensor := earth_sensor s

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
