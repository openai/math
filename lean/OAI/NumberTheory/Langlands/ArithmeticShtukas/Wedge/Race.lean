module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Portal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Exhibit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Return

/-!
# The outer mesh argument

A price race uses a simultaneous sample of pictures, indexed componentwise
by "readers". Each trajectory (such as a choice of reader) has its own portal.
All portals see the same incoming picture and price, and return charges there.
We compare returned charges by the stripe price tests on tickets. The mesh
comparison implications are:

* Thin: if all point readings return a given price, so does a grade.
* Coarse: if an outgoing price is coarser than another (typically via Weave
  on slot sampling), they return the same incoming stripe prices.
  This uses the deficit estimate (incoming mass always common).
* Cross: as two widths cross, if their difference becomes negligible,
  the corresponding price returns give the same stripe prices.

Thus when two grade readings return the same (e.g., by payment along
a separate bridge), we can continue from endpoints to totals.
These implications are for stripe prices, not the last raw-arrow
criterion of extending to charge equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open DG Filter Topology

set_option backward.isDefEq.lazyProjDelta false

universe u v

variable {I : Type} {U : UFrame I}

-- Two independent universes for readers and qualified trajectories.
set_option linter.checkUnivs false in
/-- Data for comparison at an outer node. -/
structure Race (U : UFrame I) where
  {G : Graph}
  X : Picture G
  P : Price X.C.triCat
  R : I → Type u
  {H : I → Graph}
  Y (i) : R i → Badge (H i)
  T : Type v
  row : T → ∀ i, R i
  r : ℝ
  portal (j : T) : Portal U X.C (fun i => (Y i (row j i)).C)
  {A : I → Ac.{0}}
  v (i) : R i → Sight (A i)

namespace Race

open CategoryTheory.Langlands

variable (d : Race U)

abbrev badge (j : d.T) (i) : Badge (d.H i) := d.Y i (d.row j i)
abbrev view (j : d.T) (i) := d.v i (d.row j i)

def claim (j : d.T) : d.X.C.Obj → ℂ :=
  (d.portal j).collect d.r (fun i => (d.badge j i).pay)

/-- Same incoming stripe prices on tickets. -/
def Tie (q q' : d.X.C.Obj → ℂ) : Prop :=
  ∀ (s : Stripe) (a : Form.Ticket d.G),
    s.mark d.P q (d.X.see a) = s.mark d.P q' (d.X.see a)

structure Good (k : ℝ) : Prop where
  pos : 0 < d.r
  cap (j) : ∀ᶠ i in U.f, (d.badge j i).Capped k
  exhibit : ∀ᶠ i in U.f, Exhibit k (d.v i) (d.Y i)
  fits (j) : (d.portal j).Fits d.P (fun i => (d.badge j i).price) d.r
  scan :
    Picture.Scan (fun _ => d.X) (fun j i => (d.badge j i).toPicture) d.portal

variable {d}

lemma tie_refl (q) : d.Tie q q := fun _ _ => rfl

lemma Tie.symm {q q'} (h : d.Tie q q') : d.Tie q' q :=
  fun s a => (h s a).symm

lemma Tie.trans {q q' q''} (h : d.Tie q q') (g : d.Tie q' q'') : d.Tie q q'' :=
  fun s a => (h s a).trans (g s a)

namespace Good

variable [U.CI] [BUP.Law] {k : ℝ} (h : d.Good k)
include h

lemma capped (j) : d.P.Capped (d.claim j) k :=
  (h.fits j).capped (h.cap j)

/-- Uniform tickets at the panel sample level. -/
lemma lift (a : Form.Ticket d.G) :
    ∃ b : ∀ i, Form.Ticket (d.H i),
      ∀ j s, Tendsto (fun i => (d.badge j i).value (b i) s)
        U.f (𝓝 (d.r • s.mark d.P (d.claim j) (d.X.see a))) := by
  obtain ⟨b,g⟩ := h.scan a
  exact ⟨b,fun j s => (h.fits j).earn (h.cap j) s (g j)⟩

/-- Transfer equality from points to thin readers.
The hypothesis `ends` quantifies over arbitrary choices of point. -/
lemma thin (j : d.T) {L : I → Type*} [∀ i, Nonempty (L i)]
    {p : ∀ i, L i → d.R i} {q}
    (e : ∀ᶠ i in U.f, (d.view j i).Thin (fun x => d.v i (p i x)))
    (ends : ∀ f : ∀ i, L i,
      ∃ l, d.Tie (d.claim l) q ∧ ∀ᶠ i in U.f, d.row l i = p i (f i)) :
    d.Tie (d.claim j) q := by
  intro s a
  obtain ⟨b,g⟩ := h.lift a
  refine smul_right_injective _ h.pos.ne' (tendsto_nhds_unique (g j s) ?_)
  apply Blended.converge ((h.exhibit.and e).mono fun i t =>
    t.1.thin _ t.2 (b i) s)
  intro f
  obtain ⟨l,t,u⟩ := ends f
  rw [← t s a]
  exact (g l s).congr' (u.mono fun i h => by simp only [badge,h])

/-- A coarser reading has the same ticket prices. -/
lemma coarse (j l : d.T)
    (coarse : ∀ᶠ i in U.f, Badge.Below k (d.badge j i) (d.badge l i)) :
    d.Tie (d.claim j) (d.claim l) := by
  intro s a
  obtain ⟨b,g⟩ := h.lift a
  refine smul_right_injective _ h.pos.ne' (tendsto_nhds_unique (g j s) ?_)
  exact Coarser.converge (coarse.mono fun i e => e (b i) s) (g j s).fst_nhds (g l s)

/-- Equality across near crossings. -/
lemma cross (j l m n : d.T) {u w t v : I → ℝ}
    (u1 : Tendsto u U.f (𝓝 1)) (w1 : Tendsto w U.f (𝓝 1))
    (t1 : Tendsto t U.f (𝓝 1)) (v0 : Tendsto v U.f (𝓝 0))
    (e : ∀ᶠ i in U.f,
      (d.view j i).Cross (d.view l i) (d.view m i) (d.view n i) (u i) (w i) (t i) (v i)) :
    d.Tie (d.claim j) (d.claim l) := by
  intro s a
  obtain ⟨b,g⟩ := h.lift a
  refine smul_right_injective _ h.pos.ne' (Prod.ext rfl ?_)
  refine Threads.coincide_scaled
    ((h.exhibit.and e).mono fun i f => f.1.cross f.2 (b i) s)
    u1 w1 v0 (g j s) (g l s) ?_ (g n s).fst_nhds
  have ht := t1.smul (g m s)
  rw [one_smul] at ht
  exact ht.fst_nhds

end Good
end Race
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
