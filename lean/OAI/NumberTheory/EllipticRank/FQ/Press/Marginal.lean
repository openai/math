module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Scan
public import OAI.NumberTheory.EllipticRank.Inv.API.DPI
public import OAI.NumberTheory.EllipticRank.FQ.Press.Project

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye) {c d : Stage z}

theorem Stage.Sound.project (h : c.Sound) (p : ★(∃ f, c.Project d f)) : d.Sound := by
  obtain ⟨s,a⟩ : hcard d.idx ≤ hcard c.idx ∧
      ∀ j, ∃ i, d.atSlot j = c.atSlot i := by
    standardize with p
    obtain ⟨_,i,a,_⟩ := p
    exact ⟨Nat.card_le_card_of_injective _ i.injective,fun _ => ⟨_,a _⟩⟩
  have := h.small
  refine ⟨Scale.small_of_card_le s,fun j => ?_⟩
  obtain ⟨i,e⟩ := a j; rw [e]; exact h.awake _

namespace Scan

@[internal] def Marginal (x : Scan c) (y : Scan d) :=
  ★(∃ f, c.Project d f ∧ ∀ a b, x a = x b ↔ y (f a) = y (f b))

/-- Marginal read has same entropy (independent factors don't matter). -/
theorem marginal (x : Scan c) (y : Scan d) (h : c.Sound) (m : x.Marginal y) :
    x.h ω = y.h ω := by
  obtain ⟨e,p,q,s⟩ :
      ∃ e : Stage z, ★(∃ f, c.Project d f) ∧ ★(∃ g, c.Project e g) ∧
        ★[u := x.one,v := y.one](u.block.Same (v.prod (.step e 0)).block) := by
    standardize with m
    obtain ⟨f,p,q⟩ := m
    obtain ⟨e,r,t⟩ := p.split
    refine ⟨_, ⟨_,p⟩,⟨_,(Ctx.Project.snd _ _).comp (.of_reindex r)⟩, ?_⟩
    exact (Block.Same.tap r 1 x (y.fn ∘ Prod.fst) (fun a b => by rw [q,t,t]; rfl)).trans
      (.tap_fst _ _ _)
  have t := (y.recOne ω (h.project p)).prod ((h.project q).zero ω _)
  simpa using (x.recOne ω h).same t (by standardize with s; exact s)

private theorem local_pair {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} (h : p.LocalCore c)
    (x y z : Shot c.Ω) (hx : ∀ a b, y a = y b → z a = z b → x a = x b) :
    p.ent c x ≤ p.ent c y + p.ent c z := by
  apply h.merge (v := none) (x := .tap c 1 y) (y := .tap c 1 z) (z := .tap c 1 x)
  apply (Tape.tap_pair _ _ _ _).down
  rw [Tape.tap_scene c 1 x]
  refine Test.add_le.mpr ⟨Tape.zero_le_tap ..,Test.exact_le.mpr ?_⟩
  intro a b e
  obtain ⟨u,v⟩ := Prod.mk.inj (e.eq (f := fun v => (y v,z v)) (Tape.tap_read ..))
  exact hx a b u v

theorem pair_le (x y z' : Scan c) (hc : c.Sound)
    (e : ★(∀ a b, y a = y b → z' a = z' b → x a = x b)) :
    x.h ω ≤ y.h ω + z'.h ω := by
  refine (x.recOne ω hc).stitch (y.recOne ω hc) (z'.recOne ω hc) ?_
  fqstd with e; exact fun _ h => local_pair h.db.toLocalCore _ _ _ e

private theorem local_many {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} (h : p.LocalCore c) {I : Type} (y : I → Shot c.Ω)
    (s : Finset I) (x : Shot c.Ω)
    (hx : ∀ a b, (∀ i ∈ s, (y i) a = (y i) b) → x a = x b) :
    p.ent c x ≤ ∑ i ∈ s, p.ent c (y i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e := Tape.step_stitch (P := Clock.dry) (Q := Clock.dry) c 0 0 0 (by simp)
    rw [Finset.sum_empty, show (0:ℝ) = p.fare none (0 : Tape c _) + p.fare none (0 : Tape c _) from
      by simp [h.fare_zero]]
    apply h.merge (z := .tap c 1 x)
    apply e.down
    rw [Tape.tap_scene]
    exact Test.add_le.mpr ⟨le_rfl,Test.exact_le.mpr (fun _ _ _ => hx _ _ (by simp))⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    let z : Shot c.Ω := ⟨∀ j : s, (y j).Dest, fun a j => y j a⟩
    refine le_trans (local_pair h x (y i) z ?_) (add_le_add le_rfl (ih z ?_))
    · intro a b u v; apply hx; intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact u
      · exact congrFun v ⟨j,hj⟩
    · exact fun a b l => funext fun j => l _ j.property

variable {I : Obj.{0}} [HFinite I] [z.G.Small I]

/-- Entropy subadditivity for small joint reads. -/
theorem many_le (x : Scan c) (y : I ⟶ᵢ scans c) (hc : c.Sound)
    (e : ★(∀ a b, (∀ i, y i a = y i b) → x a = x b)) :
    x.h ω ≤ Scale.sum (fun i => h ω (y i)) := by
  let r := opack fun i => (one (y i)).reader
  have t : ∀ i, Reads z ω (r i) (h ω (y i)) := fun i => by
    rw [show r i = (one (y i)).reader from by standardize; rfl]
    exact (recOne ω (y i) hc).reads
  refine (x.recOne ω hc).reads.le (reads_sum r t) hc.on ?_
  fqstd with e
  intro w hw
  let := Fintype.ofFinite I
  simp; exact local_many hw.db.toLocalCore y Finset.univ x (by simpa using e)

abbrev hs (x : Scan c) (_ : Stage.Sound c) := x.h ω

@[legal] theorem legal_h : Legal (fun c => @hs z ω c) := by
  legal_intro P c hc x hx h hh
  exact plot_reads (r := fun i => (one (x i)).reader) (by legal) (fun i => (recOne ω _ (h i)).reads)
