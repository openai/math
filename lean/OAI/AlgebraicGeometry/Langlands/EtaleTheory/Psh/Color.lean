module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh.Psh
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Prefix

/-!
# Compatible boundary cocycles for a Kummer tower
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh

set_option autoImplicit false

open CategoryTheory

variable {S : Site} {X U : Spc} {u : U ⟶ X} {i : ℕ} {A B C : Psh X}

/- The restriction and lifting lemmas as in Sh.Support, here for Psh. -/

theorem surjective_pullR (A : Psh X) (hu : S.Chart u) [Mono u] (i : ℕ) :
    Function.Surjective ((A.pullR S u).f i) := by
  exact (A.one.compare_bijective S u i).2.comp
    (Site.Prefix.extend (A := A.one) (u := 𝟙 X) hu)

lemma supported_rep (hu : S.Chart u) [Mono u] {x : A.H S i}
    (h : A.pullH S u i x = 0) :
    ∃ a ha, (A.R S).cls a ha = x ∧ (A.pullR S u).f i a = 0 := by
  induction x using Cx.induction with
  | cls a ha =>
    rw [pullH,Cx.Hom.H_cls] at h
    cases i with
    | zero =>
      exact ⟨_,_,rfl,((A.pull u).R S).eq_zero_of_cls h⟩
    | succ i =>
      obtain ⟨b,e⟩ := ((A.pull u).R S).exact_of_cls h
      obtain ⟨c,rfl⟩ := A.surjective_pullR hu i b
      refine ⟨a - (A.R S).d i c,by simp [ha],?_,?_⟩
      · rw [Cx.cls_sub _ _ _ ha ((A.R S).d_d i c)]
        simp
      · rw [map_sub, ← (A.pullR S u).comm, e, sub_self]

private lemma pullSES {f : A.Hom B} {g : B.Hom C}
    (s : LocalSES S f g) (hu : S.Chart u) :
    Cx.SES ((f.pull u).R S) ((g.pull u).R S) :=
  (s.one.pull hu).R

lemma supported_lift (hu : S.Chart u) [Mono u] {f : A.Hom B} {g : B.Hom C}
    (s : LocalSES S f g)
    {z} (h : (C.pullR S u).f i z = 0) :
    ∃ y, (g.R S).f i y = z ∧ (B.pullR S u).f i y = 0 := by
  obtain ⟨y,rfl⟩ := (s.R i).surj z
  rw [Hom.pullR] at h
  obtain ⟨x,e⟩ := ((pullSES s hu i).exact _).mp h
  obtain ⟨a,rfl⟩ := A.surjective_pullR hu i x
  refine ⟨y - (f.R S).f i a, ?_, ?_⟩
  · rw [map_sub, sub_eq_self]
    exact ((s.R i).exact _).mpr ⟨a,rfl⟩
  · rw [map_sub, Hom.pullR, e, sub_self]

variable {F : ℕ → Psh X} {f : ∀ n, (F n).Hom B} {g : ℕ → B.Hom B}

/-- For a tower of SES ending in powers of a fixed endomorphism,
lift compatible boundary cocycles supported off the given open. -/
lemma color (hu : S.Chart u) [Mono u]
    (s : ∀ n, LocalSES S (f n) (g n))
    (p : ∀ n, (F (n+1)).Hom (F n))
    (hp : ∀ n, (f n).comp (p n) = (g 0).comp (f (n+1)))
    (hg : ∀ n, g (n+1) = (g n).comp (g 0))
    (x : B.H S i) (h : B.pullH S u i x = 0) :
    ∃ z : ∀ n, ((F n).R S).cycles (i+1), ∀ n,
      ((F n).R S).cls (z n).val (z n).property = (s n).R.δ i x ∧
      ((F n).pullR S u).f _ (z n).val = 0 ∧
      ((p n).R S).f _ (z (n+1)).val = (z n).val := by
  obtain ⟨b,hb,rfl,r⟩ := supported_rep hu h
  let T := {y // (B.pullR S u).f i y = 0}
  have lift (y : T) : ∃ z : T, ((g 0).R S).f i z = y.val := by
    obtain ⟨_,e,k⟩ := supported_lift hu (s 0) y.property
    exact ⟨⟨_,k⟩,e⟩
  choose l hl using lift
  let y (n : ℕ) : T := Nat.rec (l ⟨b,r⟩) (fun _ => l) n
  have ey (n) : ((g 0).R S).f i (y (n+1)) = (y n).val := hl _
  have hy (n) : ((g n).R S).f i (y n).val = b := by
    induction n with
    | zero => exact hl _
    | succ n ih =>
      rw [hg n, Hom.comp_R]
      change ((g n).R S).f i (((g 0).R S).f i (y (n+1))) = b
      rw [ey,ih]
  have ex (n) : ∃ z : ((F n).R S).cycles (i+1),
      ((f n).R S).f _ z.val = (B.R S).d i (y n).val := by
    obtain ⟨z,hz⟩ := (((s n).R _).exact ((B.R S).d i (y n).val)).mp (by
      rw [← Cx.Hom.comm, hy, hb])
    exact ⟨⟨z,(s n).R.cocycle_of (by rw [hz,Cx.d_d])⟩,hz⟩
  choose z hz using ex
  refine ⟨z, fun n => ⟨((s n).R.δ_cls b hb _ _ (hy n) (hz n)).symm, ?_, ?_⟩⟩
  · apply (pullSES (s n) hu _).inj
    rw [map_zero, ← (f n).pullR, hz, ← Cx.Hom.comm, (y n).property,map_zero]
  · apply ((s n).R _).inj
    change (((f n).R S).comp ((p n).R S)).f _ _ = _
    rw [← Hom.comp_R,hp,Hom.comp_R,hz]
    change ((g 0).R S).f _ (((f (n+1)).R S).f _ _) = _
    rw [hz, ← Cx.Hom.comm, ey]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Psh
