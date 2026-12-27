module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Residual

/-!
# Residue flexibility
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

variable {P Q : p.Point i}

lemma Point.prox_red (P : p.Point i) {T : Type*} {f g : T → L}
    (h : P.vert.Prox f g) (a) :
    red (P (f a)) = red (P (g a)) := by
  obtain ⟨j,e⟩ := P.sign
  rw [← e,← e,h.red_pt]

lemma Over.compare {u : p.Point i → ProbeField q} (hu : Over (B q) u)
    (le : ∀ P, ‖u P‖ ≤ 1)
    (M N : p.Motion q) (hm : M.σ ∈ Iq q) (hn : N.σ ∈ Iq q)
    (prox : P.vert.Prox M.op N.op) :
    red (M.lift (u (M.backI i hm P))) = red (N.lift (u (N.backI i hn P))) := by
  obtain ⟨_,_,_,_,h⟩ := hu.residual le
  rw [h _ _ hm _ M.sweeps,h _ _ hn _ N.sweeps]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Motion.backI,M.back_lift,Motion.backI,N.back_lift,P.prox_red prox]

lemma Captured.fill {x : ProbeField q} (hx : Captured (B q) P x) (le : ‖x‖ ≤ 1) :
    ∃ u, Over (B q) u ∧ (∀ Q, ‖u Q‖ ≤ 1) ∧ u P = x ∧
      ∀ Q, ¬ Branch P Q → u Q = 0 := by
  let A (Q : p.Point i) (y : ProbeField q) :=
    ‖y‖ ≤ 1 ∧ (Q = P → y = x) ∧ (¬ Branch P Q → y = 0)
  suffices ∃ u, Over (B q) u ∧ ∀ Q, A Q (u Q) by
    obtain ⟨u,h,h'⟩ := this
    exact ⟨u,h,fun Q => (h' Q).1,(h' P).2.1 rfl,fun Q => (h' Q).2.2⟩
  refine Over.choose _ fun Q => ?_
  by_cases b : Branch P Q
  · obtain ⟨h,hh,c⟩ := b
    refine ⟨h x,hx.map (fun _ hy => (hh _ hy).symm ▸ hy) c,fun g hg R d =>
      ⟨(hx.normB (hg.mul hh).steady).trans_le le, ?_,
        fun n => (n ⟨_,hg.mul hh,d.mul c⟩).elim⟩⟩
    rintro rfl
    exact hx _ (hg.mul hh) (d.mul c)
  · refine ⟨0,const (zero_mem _),fun g hg R d => ?_⟩
    rw [map_zero]
    exact ⟨by simp,by rintro rfl; exact (b ⟨_,hg.inv,d.inv⟩).elim,fun _ => rfl⟩

lemma flex (p : Projects s) (q : Nat.Primes) : p.Flex q := by
  intro M N hm hn i P prox
  have c : Captured (B q) (M.backI i hm P) 1 := .const (one_mem _)
  obtain ⟨u,hu,le,e,z⟩ := c.fill norm_one.le
  by_contra n
  have h := hu.compare le M N hm hn prox
  rw [e,z _ n,map_one,map_zero,red_one,red_zero] at h
  exact one_ne_zero h

lemma Motion.attune (M : p.Motion q) (hm : M.σ ∈ Iq q)
    (prox : P.vert.Prox M.op id) :
    ∃ g, Sweeps M.σ g ∧ (∀ a, g (P a) = P (M.op a)) ∧
      ∀ x, Captured (B q) P x → red (g x) = red x := by
  let I := Motion.trivial p q
  have hi : I.σ ∈ Iq q := one_mem _
  obtain ⟨h,hh,c⟩ : Branch P (M.backI i hm P) := (p.flex q M I hm hi i P prox).symm
  have sw : Sweeps M.σ (M.lift*h) := by
    simpa only [mul_one] using M.sweeps.mul (Sweeps.one_iff.mpr hh)
  refine ⟨_,sw,fun a => (congrArg M.lift (c a)).trans (M.back_lift _ _ _),fun x hx => ?_⟩
  by_cases le : ‖x‖ ≤ 1
  · obtain ⟨u,hu,b,e,-⟩ := hx.fill le
    have y := hu.compare b M I hm hi prox
    rw [← hu _ hh _ _ c] at y
    exact e ▸ y
  · rw [red_out le,red_out (by rwa [hx.normB sw.steady])]

lemma attune (P : p.Point i) {σ : Gq q} (hi : σ ∈ Iq q)
    {f : L ≃+* L} (hf : Above σ f) (fix : f s = s) (prox : P.vert.Prox f id) :
    ∃ g, Sweeps σ g ∧ (∀ a, g (P a) = P (f a)) ∧
      ∀ x, Captured (B q) P x → red (g x) = red x :=
  let ⟨_,sw⟩ := sweeps_exists σ
  Motion.attune ⟨_,_,_,hf,fix,sw⟩ hi prox

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
