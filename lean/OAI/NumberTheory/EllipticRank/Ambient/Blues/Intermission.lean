module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Stalls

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

variable [z.Starry] [Spectrum.WAPI]

open scoped Classical in
/-- Section to slot with coefficient action. Totalized compatibly with `Legal`.
 Uses pair relation as graph (`ribbon_graph`). The `cast_mark` law is then our tool
 for checking laws of operations. -/
def castLine (s : Slot) (x : ℝˢ) (A : z.Col) : z.V x ⟶ₕ z.X s :=
  if h : z.Lamp s ∧ z.cfg.Strip x ∧ z.Handy A then
    (z.ribbon s x s.mu A).toHom (z.ribbon_graph h.1 h.2.1 h.2.2)
  else 0

@[legal] lemma legal_castLine : Legal z.castLine := by unfold castLine; legal

lemma cast_graph (hs : z.Lamp s) (hx : z.cfg.Strip x) (ha : z.Handy A) :
    (z.castLine s x A).graph = z.ribbon s x s.mu A := by
  rw [castLine,dite_eq_left ⟨hs,hx,ha⟩,Sub.graph_toHom]

lemma cast_zone (hs : z.Lamp s) (hx : z.cfg.Strip x) (ha : z.Handy A) :
    (z.castLine s x A).graph.zone = z.pairzone s x s.mu A := by
  rw [z.cast_graph hs hx ha,z.ribbon_zone hs hx hs.mu ha]

lemma cast_mark (hs : z.Lamp s) (hx : z.cfg.Strip x) (ha : z.Handy A)
    (p : (z.V x).El ⊤) :
    ∀ᶠ b : z.Bench in atTop,
      b.mark s (z.castLine s x A p) = b.tint s A (b.mark s p) := by
  apply z.ribbon_play hs hx hs.mu ha
  rw [←z.cast_graph hs hx ha]
  exact Hom.pair_mem_graph.mpr rfl

/-- Evaluation of sections. -/
abbrev ev (s : Slot) (x : ℝˢ) : z.V x ⟶ₕ z.X s := z.castLine s x 1
/-- Branch action. -/
abbrev br (s : Slot) (A : z.Col) : z.X s ⟶ₕ z.X s := z.castLine s s.mu A
/-- Restriction of slots. -/
abbrev res (s t : Slot) : z.X s ⟶ₕ z.X t := z.ev t s.mu

@[legal] lemma legal_ev : Legal z.ev := by unfold ev; legal
@[legal] lemma legal_br : Legal z.br := by unfold br; legal
@[legal] lemma legal_res : Legal z.res := by unfold res; legal

lemma ev_mark (hs : z.Lamp s) (hx : z.cfg.Strip x) (p : (z.V x).El ⊤) :
    ∀ᶠ b : z.Bench in atTop, b.mark s (z.ev s x p) = b.mark s p :=
  (z.cast_mark hs hx z.handy_one p).mono (fun b h => h.trans (b.tint_one ..))

lemma br_mark (hs : z.Lamp s) (ha : z.Handy A) (p : (z.X s).El ⊤) :
    ∀ᶠ b : z.Bench in atTop, b.mark s (z.br s A p) = b.tint s A (b.mark s p) :=
  z.cast_mark hs hs.mu ha p

lemma res_mark (hs : z.Lamp s) (le : t ≤ s) (p : (z.X s).El ⊤) :
    ∀ᶠ b : z.Bench in atTop, b.mark t (z.res s t p) = b.mark t p :=
  z.ev_mark (hs.mono le) hs.mu p

lemma ev_self (hs : z.Lamp s) : z.ev s s.mu = Hom.id _ := by
  ext p
  rw [Hom.id_apply]
  exact z.marked_ext hs (z.ev_mark hs hs.mu p)
