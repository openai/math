module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Intermission

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater
namespace Run
variable (z : Run)
local instance : HFinite z.high.L := z.toPlayhouse.fin

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

lemma res_ev (hs : z.Lamp s) (le : t ≤ s) (hx : z.cfg.Strip x) :
    (z.res s t).comp (z.ev s x) = z.ev t x := by
  have ht := hs.mono le
  ext p
  rw [Hom.comp_apply]
  apply z.marked_ext ht
  filter_upwards [z.ev_mark hs hx p,z.ev_mark ht hx p,z.res_mark hs le (z.ev s x p)]
    with b h k e
  rw [e,k]
  exact b.echo_mono le h

lemma res_br (hs : z.Lamp s) (le : t ≤ s) (ha : z.Handy A) :
    (z.res s t).comp (z.br s A) = (z.br t A).comp (z.res s t) := by
  have ht := hs.mono le
  ext p
  rw [Hom.comp_apply,Hom.comp_apply]
  apply z.marked_ext ht
  filter_upwards [z.br_mark hs ha p,z.br_mark ht ha (z.res s t p),
      z.res_mark hs le (z.br s A p),z.res_mark hs le p] with b h k e l
  rw [e,k,l]
  exact b.echo_tint_mono le h

lemma br_one (hs : z.Lamp s) : z.br s 1 = Hom.id _ :=
  z.ev_self hs

lemma br_add {B} (hs : z.Lamp s)
    (ha : z.Handy A) (hb : z.Handy B) (hc : z.Handy (A+B)) :
    z.br s (A+B) = z.br s A + z.br s B := by
  ext p
  rw [Hom.add_apply]
  apply z.marked_ext hs
  filter_upwards [z.br_mark hs ha p,z.br_mark hs hb p,z.br_mark hs hc p,
    z.mark_add s (z.br s A p) (z.br s B p) hs.mu] with b h k e l
  rw [l,e,h,k,b.tint_add]

lemma br_mul {B} (hs : z.Lamp s)
    (ha : z.Handy A) (hb : z.Handy B) (hc : z.Handy (A*B)) :
    z.br s (A*B) = (z.br s A).comp (z.br s B) := by
  ext p
  rw [Hom.comp_apply]
  apply z.marked_ext hs
  filter_upwards [z.br_mark hs ha (z.br s B p),z.br_mark hs hb p,z.br_mark hs hc p]
    with b h k e
  rw [e,h,k,b.tint_mul]

/-- If full, use inverse on `Dye` (where all coefficients act) to check injectivity. -/
lemma br_full (hs : z.Lamp s) (ha : z.Handy A) (full : ∀ σ, z.cfg.Full (A σ)) :
    (z.br s A).Bijective := by
  obtain ⟨B,e⟩ : ∃ B : z.Col, B*A = 1 := by
    pstd with full
    classical
    let : Fintype P.L := Fintype.ofFinite _
    have u (σ) : IsUnit (A σ) := Matrix.mulVec_injective_iff_isUnit.mp (full σ)
    exact ⟨fun σ => ↑((u σ).unit⁻¹),funext fun σ => (u σ).unit.inv_mul⟩
  refine Hom.Injective.bijective (Hom.injective_iff_top.mpr ?_) le_rfl
  intro p q h
  apply z.marked_ext hs
  filter_upwards [z.br_mark hs ha p,z.br_mark hs ha q] with b k l
  rw [h] at k
  have eq := congrArg (b.tint s B) (k.symm.trans l)
  rwa [←b.tint_mul,←b.tint_mul,e,b.tint_one,b.tint_one] at eq
