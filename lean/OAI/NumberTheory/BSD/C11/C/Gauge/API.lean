module

public import OAI.NumberTheory.BSD.C11.C.Gauge.Defs

/-!
# Path code lemmas

Use `[GaugeAPI]`. Test line positivity, section arrows criterion on
k-fibers, joint injectivity, ranks, compatibility with multiplication.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG AuxGeom ShaFiniteness Stage Obj HeckeWeil.AR Function
open scoped AuxFast

class GaugeAPI : Prop where
  fiber_testLine_deg {ι : Type} [Fintype ι] {H : Line M.sp} {d : ℤ}
      (h : Deg' H d) (t : ι → Tors) (w : ι → ℤ) (y : (pow ι).K) :
    Deg' (fiber (testLine t w H) y) d
  isSec_testLine {ι : Type} [Fintype ι] {H : Line M.sp} {d : ℤ}
      (h : Deg' H d) (hd : 0 < d) (t : ι → Tors) (w : ι → ℤ) :
    IsSec (testLine t w H)
  rank_testVB {ι : Type} [Fintype ι] {H : Line M.sp} {d : ℤ}
      (h : Deg' H d) (hd : 0 < d) (t : ι → Tors) (w : ι → ℤ) :
    ((testVB t w H).rank : ℤ) = d
  readVB_joint {ι : Type} [Fintype ι] {H : Line M.sp} {d : ℤ}
      (h : Deg' H d) (hd : 0 < d) {A : Finset Tors} (hA : d < A.card)
      {t : ι → Tors} {w : ι → ℤ} {p : Point (pow ι).sp} {x y}
      (he : ∀ r ∈ A, (readVB t w H r).fiber p x = (readVB t w H r).fiber p y) :
    x = y
  lift_readVB {ι : Type} [Fintype ι] {H : Line M.sp} {d : ℤ}
      (h : Deg' H d) (hd : 0 < d) {t : ι → Tors} {w : ι → ℤ}
      {V : VB (pow ι).sp} (f : ∀ r, V ⟶ᵥ (taut (walk t w r)).vb)
      (hf : ∀ y x, (fun r => fib (f r) y x ()) ∈ Γ (fiber (testLine t w H) y)) :
    ∃ a : V ⟶ᵥ testVB t w H, ∀ r, (readVB t w H r).comp a = f r
  ev_injective {ι : Type} [Fintype ι] {C : Stage} {W : C.Obj}
      (G : Gauge W ι) {H : Line M.sp} {d : ℤ}
      (h : Deg' H d) (hd : 0 < d) {A : Finset Tors} (hA : d < A.card)
      (t : ι → Tors) (w : ι → ℤ) :
    Injective (G.ev t w H A)
  action_len {ι : Type} [Fintype ι] {C : Stage} [C.Strict] {W : C.Obj}
      {G : Gauge W ι} {e : W.End} {f : G.F.Hom G.F}
      (he : G.Action e f) (h : G.F.Exact) (V : VB (pow ι).sp) :
    len (f.on V).range = len e.range * V.rank

namespace Gauge

variable {ι : Type} [Fintype ι] {C : Stage} {W : C.Obj} {G : Gauge W ι}
  {k : C.Scalars Kalg} {e : W.End} {f : G.F.Hom G.F}
  {H H' : Line M.sp} {d d' : ℤ}
  {t : ι → Tors} {w : ι → ℤ} {A : Finset Tors}

lemma Action.read_apply (he : G.Action e f)
    (x : G.F.on (testVB t w H)) (r : Tors) :
    G.read t w H r (f.on _ x) = e (G.read t w H r x) := by
  unfold read LexMod.hom LexMod.Hom.on
  rw [Obj.Hom.comp_apply, ← f.naturality_apply]
  exact DFunLike.congr_fun (he _) _

lemma Action.ev_comp (he : G.Action e f)
    (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp) (A : Finset Tors) :
    G.ev t w H A ∘ₒ f.on _ = Obj.Hom.piMap (fun _ => e) ∘ₒ G.ev t w H A :=
  Obj.Hom.ext (fun x => funext fun r => he.read_apply x r)

lemma Acts.pool_mem (he : G.Acts e) {z : Tors → W} (hz : z ∈ G.pool t w H) :
    (fun r => e (z r)) ∈ G.pool t w H := by
  obtain ⟨f,hf⟩ := he
  obtain ⟨x,hx⟩ := mem_pool.mp hz
  exact mem_pool.mpr ⟨f.on _ x, fun r => (hf.read_apply x r).trans (by rw [hx])⟩

lemma Acts.code_stable (he : G.Acts e)
    (t : ι → Tors) (w : ι → ℤ) (H : Line M.sp) (A : Finset Tors) :
    (Obj.Hom.piMap (fun _ => e)).map (G.code t w H A) ≤ G.code t w H A := by
  apply Obj.Hom.map_le.mpr
  intro z hz
  obtain ⟨y,hy,hyz⟩ := mem_code_pool.mp hz
  exact mem_code_pool.mpr ⟨_,he.pool_mem hy,fun r => congrArg e (hyz r)⟩

variable [GaugeAPI]

lemma pool_of_sections (G : Gauge W ι)
    (h : Deg' H d) (hd : 0 < d) {V : VB (pow ι).sp}
    (a : ∀ r, V ⟶ᵥ (taut (walk t w r)).vb)
    (ha : ∀ y x, (fun r => fib (a r) y x ()) ∈ Γ (fiber (testLine t w H) y))
    (v : G.F.on V) :
    (fun r => (G.gauge _).hom (G.F.hom (a r) v)) ∈ G.pool t w H := by
  obtain ⟨b,hb⟩ := GaugeAPI.lift_readVB h hd a ha
  refine mem_pool.mpr ⟨G.F.hom b v, fun r => ?_⟩
  rw [← hb, LexMod.hom_comp]
  rfl

lemma pool_mul (hl : G.F.IsLinear k) (h : Deg' H d) (hd : 0 < d)
    (h' : Deg' H' d') (hd' : 0 < d') {s : Tors → Kalg} (hs : s ∈ Γ (H' - H))
    {z : Tors → W} (hz : z ∈ G.pool t w H) :
    (fun r => k.map W (s r) (z r)) ∈ G.pool t w H' := by
  obtain ⟨v,hv⟩ := mem_pool.mp hz
  let a (r) := s r • readVB t w H r
  have e₁ : (fun r => k.map W (s r) (z r)) =
      fun r => (G.gauge _).hom (G.F.hom (a r) v) := by
    funext r
    rw [← hv]
    dsimp only [a, read, LexMod.hom]
    rw [hl.map_smul, Scalars.act_apply, k.comm_apply]
    rfl
  rw [e₁]
  refine G.pool_of_sections h' hd' a (fun y x => ?_) v
  have e₂ : (fun r => fib (a r) y x ()) = s * secRow (testLine t w H) y x := by
    funext r
    dsimp only [a]
    rw [fib_smul, LinearMap.smul_apply, Pi.smul_apply, fib_readVB _ _ _ h.rigid]
    rfl
  have e₃ : fiber (testLine t w H') y = H' - H + fiber (testLine t w H) y := by
    rw [fiber_testLine, fiber_testLine, add_left_comm (H'-H), sub_add_cancel]
  rw [e₂, e₃]
  exact ΓOn.mul hs ((GaugeAPI.isSec_testLine h hd t w).mem _ _)

lemma code_mul (hl : G.F.IsLinear k) (h : Deg' H d) (hd : 0 < d)
    (h' : Deg' H' d') (hd' : 0 < d') {s : Tors → Kalg} (hs : s ∈ Γ (H' - H))
    {z : C.copies A W} (hz : z ∈ G.code t w H A) :
    (fun r : A => k.map W (s r) (z r)) ∈ G.code t w H' A := by
  obtain ⟨y,hy,hyz⟩ := mem_code_pool.mp hz
  exact mem_code_pool.mpr ⟨_,pool_mul hl h hd h' hd' hs hy,fun r => by rw [hyz]⟩

section Rank

variable [C.Strict]

lemma vol_on (h : G.F.Exact) (V : VB (pow ι).sp) :
    (G.F.on V).vol = W.vol * V.rank := by
  have ha : G.Action W.id G.F.id := fun _ => rfl
  have hh := GaugeAPI.action_len ha h V
  change len ((G.F.on V).id.map ⊤) = len (W.id.map ⊤) * _ at hh
  rw [Obj.Hom.id_map, Obj.Hom.id_map] at hh
  exact hh

lemma vol_testVB (hx : G.F.Exact) (h : Deg' H d) (hd : 0 < d)
    (t : ι → Tors) (w : ι → ℤ) :
    (G.F.on (testVB t w H)).vol = W.vol * d := by
  rw [vol_on hx, ← GaugeAPI.rank_testVB h hd t w, Int.cast_natCast]

lemma len_code (hx : G.F.Exact) (h : Deg' H d) (hd : 0 < d) (hA : d < A.card)
    (t : ι → Tors) (w : ι → ℤ) :
    len (G.code t w H A) = W.vol * d :=
  (Obj.Hom.len_map_of_injective (GaugeAPI.ev_injective G h hd hA t w) ⊤).trans
    (vol_testVB hx h hd t w)

lemma Acts.len_map_code (he : G.Acts e) (hx : G.F.Exact)
    (h : Deg' H d) (hd : 0 < d) (hA : d < A.card)
    (t : ι → Tors) (w : ι → ℤ) :
    len ((Obj.Hom.piMap (fun _ => e)).map (G.code t w H A)) =
      len e.range * d := by
  obtain ⟨f,hf⟩ := he
  rw [code, Obj.Hom.range, ← Obj.Hom.comp_map, ← hf.ev_comp, Obj.Hom.comp_map,
    Obj.Hom.len_map_of_injective (GaugeAPI.ev_injective G h hd hA t w),
    ← GaugeAPI.rank_testVB h hd t w, Int.cast_natCast]
  exact GaugeAPI.action_len hf hx _

end Rank

end Gauge
end OAI.NumberTheory.BSD.C11
