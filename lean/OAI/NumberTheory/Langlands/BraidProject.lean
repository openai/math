module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealLaw.IdealProject
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Weighs.BraidLaw
import OAI.NumberTheory.Langlands.Profile.ShadowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDepth

/-!
# Contact across level projection; assembly
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Tape Arith Profile _root_.MeasureTheory

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape B.P L}
  {J : Type} [Group J] [TopologicalSpace J]
  [MeasurableSpace J] [BorelSpace J] [IsCompactLie J]

namespace Profile

variable {f : G →ₜ* J} {A C b d : Profile J}

omit [IsCompactLie J] in
private theorem shade {p} (h : p ∈ (A.pull f).shadow) :
    (TimeGroup.map f p.1, p.2) ∈ A.shadow := by
  have c : IsClosed {p : TimeGroup G × ℝ | (TimeGroup.map f p.1, p.2) ∈ A.shadow} :=
    isClosed_closure.preimage
      (((TimeGroup.map f).continuous.comp continuous_fst).prodMk continuous_snd)
  exact closure_minimal (s := (A.pull f).subgraph)
    (fun _ hs => subset_closure (s := A.subgraph) hs) c h

omit [IsCompactLie J] in
theorem Covers.pull_grow (h : C.Covers (grow A.shadow b.shadow)) (f : G →ₜ* J) :
    (C.pull f).Covers (grow (A.pull f).shadow (b.pull f).shadow) := by
  rw [covers_grow] at *
  intro p hp q hq
  rw [pull_apply,map_mul]
  exact h _ (shade hp) _ (shade hq)

theorem Covers.pull_upper (h : d.Covers (upper A C)) (f : G →ₜ* J) :
    (d.pull f).Covers (upper (A.pull f) (C.pull f)) := by
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩ := (mem_upper _ _).mp hz
  dsimp only
  rw [pull_apply,map_mul,map_inv]
  exact h _ ((mem_upper ..).mpr ⟨_, shade hp, _, shade hq, rfl⟩)

end Profile

namespace ArithmeticIntersections.PrimeMotion

structure Testimony (m : PrimeMotion B.P G) : Prop where
  foundry : m.Foundry
  ideal : m.IsContactIdeal m.contactIdeal
  braid {L : ℝ} {t : Tape B.P L} {l : t.Label G} : l.Speaks m → m.BraidLaw l

structure Reeds (m : PrimeMotion B.P G) (n : PrimeMotion B.P J) (f : G →ₜ* J)
    (l : t.Label G) (k : t.Label J) : Prop where
  up : l.Speaks m
  down : k.Speaks n
  regular (A : Profile J) : k.Regular A → l.Regular (A.pull f)
  ker (A : Profile J) w : k.kernel w A = l.kernel w (A.pull f)

variable {f : G →ₜ* J} {m : PrimeMotion B.P G} {n : PrimeMotion B.P J}
  {l : t.Label G} {k : t.Label J} (r : Reeds m n f l k)

namespace Reeds
include r

theorem braid (hf : Function.Surjective f) {w} {A C : Profile J} (ok : k.BraidOK w 0 A C) :
    l.BraidOK w 0 (A.pull f) (C.pull f) := by
  have reg {X} (hx : k.RegularLsc X) : l.RegularLsc (X.pull f) :=
    ⟨r.regular _ hx.regular,hx.lsc.comp (TimeGroup.map f).continuous⟩
  refine ⟨reg ok.prior,reg ok.left,reg ok.right,
    congrArg (fun X : Profile J => X.pull f) ok.apart,?_⟩
  exact ((0+C+A).mass_pull f hf).trans_lt ok.broad

theorem etch (A C : Profile J) w I :
    l.etched w (A.pull f) (C.pull f) I ↔ k.etched w A C I := by
  unfold Label.etched
  rw [r.ker,r.ker]

end Reeds

theorem Testimony.project (g : Testimony m) (h : Testimony n) (r : Reeds m n f l k)
    (hf : Function.Surjective f) {b} (hb : InCone n.intensity b) (hb1 : b 1 = 0) :
    m.contactIdeal (b ∘ TimeGroup.map f) = n.contactIdeal b := by
  have prop : IsProperMap (TimeGroup.map f) :=
    isProperMap_of_comp_of_t2 (map_continuous _) continuous_fst isProperMap_fst_of_compactSpace
  rewrite [← IdealLaw.roll_eq (I := m.contactIdeal) hb1]
  refine ((g.ideal.push prop.continuous.measurable).equal h.ideal.toIdealLaw
    (g.foundry.finite.push prop (map_one _)) h.foundry.finite ?_).2 b hb
  intro a d ha hd had
  rewrite [IdealLaw.roll_eq ha.at_one, IdealLaw.roll_eq hd.at_one]
  change m.contactIdeal (d.pull f) ≤ n.contactIdeal a ∧ n.contactIdeal d ≤ m.contactIdeal (a.pull f)
  obtain ⟨w,A,C,ok,pos,-,-,-,cov,upp⟩ := (h.braid r.down).marker ha hd had
  have ok' := r.braid hf ok
  have pos' := pos.trans_eq (A.mass_pull f hf).symm
  have u := g.foundry.mechanics r.up
  have v := h.foundry.mechanics r.down
  have s := g.ideal.tracks _ r.up
  have t := h.ideal.tracks _ r.down
  exact ⟨s.upper_of_etch u.toGear u.markMatch ok' pos' (hd.pull f) (upp.pull_upper f)
      ((r.etch A C w (n.contactIdeal a)).mpr (t.lower v.toGear ok ha cov)),
    t.upper_of_etch v.toGear v.markMatch ok pos hd upp
      ((r.etch A C w (m.contactIdeal (a.pull f))).mp (s.lower u.toGear ok' (ha.pull f) (cov.pull_grow f)))⟩

theorem Testimony.contact [SlopeTensor B.R] (g : Testimony m)
    (supply : ∀ {J : Type} [Group J] [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]
      [IsCompactLie J] {n : PrimeMotion B.P J}, n.IsLevel →
      ∀ {f : G →ₜ* J}, Function.Surjective f → m.Transition n (TimeGroup.map f) →
      Testimony n ∧ ∃ L, ∃ t : Tape B.P L, ∃ l : t.Label G, ∃ k, Reeds m n f l k) :
    ContactLaw m where
  finite := g.foundry.finite
  ideal := g.ideal
  braid := g.braid
  torsion _ := inferInstance
  cone h := h.asCone.cone g.foundry.finite
  depth_zero e := by rw [contactDepth, g.ideal.zero, Ideal.loss_one]
  depth_add e _ _ hx hy := by rw [contactDepth, g.ideal.add hx hy, Ideal.loss_mul]; rfl
  depth_mono e _ _ hx hy le := Ideal.loss_anti e (g.ideal.ae_antitone hx hy le)
  depth_smul e _ _ hx hr := g.ideal.loss_smul e hx hr
  continuous_depth v b := Ideal.continuous_loss _ v
  project hn _ hf ht _ hb h1 := by
    obtain ⟨h,_,_,_,_,r⟩ := supply hn hf ht
    exact g.project h r hf hb h1

end ArithmeticIntersections.PrimeMotion
end OAI.NumberTheory.Langlands
