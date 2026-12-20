module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.MarkerInk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

section
omit [PrismAPI]
variable {G' : Scale} {kx : HX.Sig G'} {C' : HX G' kx} {X Y : C'.Obj}

lemma hull_eq (h : X.den = ⊥) {R : C'.Zone X.wire} (le : R ≤ X.num) :
    (X.hull R).zone = R := by
  change (R ⊓ X.num) ⊔ X.den = R
  rw [h,sup_bot_eq,inf_eq_left.mpr le]

lemma den_prod (h : X.den = ⊥) (k : Y.den = ⊥) : (X ×ₕ Y).den = ⊥ := by
  rw [←Zone.dim_eq_zero]
  change (X.den.prod Y.den).dim = _
  rw [Zone.dim_prod,h,k]; simp

end

/-- Pair relation on sections. -/
def ribbon (s : Slot) (x y : ℝˢ) (A : z.Col) : (z.V x ×ₕ z.V y).Sub :=
  (z.V x ×ₕ z.V y).hull (z.pairzone s x y A)

@[legal] lemma legal_ribbon : Legal z.ribbon := by unfold ribbon pairzone; legal

lemma deny (x y) : (z.V x ×ₕ z.V y).den = ⊥ :=
  den_prod rfl rfl

variable [z.Starry] (hs : z.Lamp s) (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (ha : z.Handy A)
include hs hx hy ha

lemma ribbon_zone : (z.ribbon s x y A).zone = z.pairzone s x y A := by
  refine hull_eq (z.deny ..) ?_
  change _ ≤ (z.sheets.v x).prod (z.sheets.v y)
  rw [z.axis_strip hx,z.axis_strip hy]
  exact z.pairzone_le hs.1 (z.fits hx) (z.fits hy) ha

lemma ribbon_dim :
    (z.V x).dim + (z.V y).dim - (z.X s).dim ≤ (z.ribbon s x y A).dim := by
  rw [z.sheet_dim hx,z.sheet_dim hy,z.sheet_dim hs.mu,
    ←mul_add,←mul_sub,Sub.dim,z.ribbon_zone hs hx hy ha,z.deny,Zone.dim_bot,sub_zero]
  exact z.pairzone_dim hs.1 (z.fits hx) (z.fits hy) ha

lemma ribbon_play {p : (z.V x).El ⊤} {q : (z.V y).El ⊤}
    (m : p.pair q ∈ₕ z.ribbon s x y A) :
    ∀ᶠ b : z.Bench in atTop, b.mark s q = b.tint s A (b.mark s p) := by
  rw [z.pair_sub,z.ribbon_zone hs hx hy ha] at m
  simpa only [Pin.fst_pair,Pin.snd_pair] using
    CardSound.playback ⟨hs.1,z.fits hx,z.fits hy,ha⟩ m

omit hy in
/-- With output at the critical width, the pair relation gives a graph:
 vertical zero by playback and detection (`marked_ext`), then dimension forces total. -/
lemma ribbon_graph [Spectrum.WAPI] :
    (z.ribbon s x s.mu A).IsGraph ⊤ := by
  let R := z.ribbon s x s.mu A
  have vert : R.vert = ⊥ := by
    apply eq_bot_iff.mpr
    rw [Sub.le_iff]
    intro q m
    rw [Sub.mem_bot]
    apply z.marked_ext hs
    filter_upwards [z.ribbon_play hs hx hs.mu ha (Sub.mem_vert.mp m)] with b e
    rw [e,Bench.mark_zero,map_zero,Bench.mark_zero]
  have dom : R.dom = ⊤ := by
    have d := z.ribbon_dim hs hx hs.mu ha
    change _ ≤ R.dim at d
    rw [←R.dim_vert_add_dom,vert,Sub.dim_bot,zero_add,add_sub_cancel_right] at d
    exact Sub.eq_of_le_of_dim_ge le_top d
  rw [Sub.isGraph_iff, dom, vert]
  exact ⟨fun _ h => h,fun _ h => h⟩
