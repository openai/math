module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Interpolation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Ridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.VertexLift.VertexLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Denom

/-!
# Simultaneous residue strengthening
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

section Reanchor

variable {v : Widget q L}

lemma realize (p : Projects s) (hv : v.Gauss s)
    (r : Res v.K →ₐ[kq q] Crest q) (hr : r (red (v.pt s)) = red i.edgeBase)
    {σ : Gq q} (hi : σ ∈ Iq q) {f : L ≃+* L} (hf : Above σ f) (fix : f s = s) :
    ∃ P : p.Point i, ∀ a, red (P a) = r (red (v.pt (f a))) := by
  obtain ⟨g,hg,-,e,h⟩ := VertexLift.reanchor p hv (inv_mem hi) r _
    (hr.symm ▸ red_self i.fresh.norm.le)
  let j : L →ₐ[ℂ] ProbeField q :=
    { g.comp (v.pt.toRingHom.comp f.toRingHom) with
      commutes' := fun a => by
        change g (v.pt (f _)) = _
        rw [hf,v.pt.commutes,hg,map_inv]; simp }
  exact ⟨⟨j, by change g (v.pt (f _)) = _; rw [fix,e]⟩,fun a => h _⟩

lemma Point.sign (P : p.Point i) :
    ∃ j : Res P.vert.K →ₐ[kq q] Crest q,
      ∀ a, j (red (P.vert.pt a)) = red (P a) := by
  obtain ⟨g,hg,e⟩ := P.vert.extend_alg P.hom (fun _ => rfl)
  let f : P.vert.K →ₐ[Cp q] ProbeField q :=
    { g.toRingHom with
      commutes' := fun a => by
        change g _ = _
        rw [← to_arch q _,← to_arch q _,g.commutes] }
  exact ⟨Res.mapAlg f hg,fun a => (Res.mapAlg_red f hg _).trans (congrArg red (e a))⟩

lemma Point.wave (P : p.Point i) {σ : Crest q ≃+* Crest q}
    (hσ : Fixes coastal σ) :
    ∃ Q : p.Point i, ∀ a, red (Q a) = σ (red (P a)) := by
  obtain ⟨j,e⟩ := P.sign
  let r : Crest q →ₐ[kq q] Crest q :=
    { σ.toRingHom with commutes' := fun a => hσ _ (coastal_const a) }
  obtain ⟨Q,h⟩ := p.realize P.gauss_s (r.comp j) (by
    rw [AlgHom.comp_apply,e,P.at_s]; exact hσ _ i.coastal_edge)
    (one_mem _) (f := 1) ((above_one q).mpr (fun _ => rfl)) rfl
  exact ⟨Q,fun a => by rw [h,AlgHom.comp_apply,e]; rfl⟩

end Reanchor

private lemma strict (T : Roller q) (w : Finset T.J) (a : T.J → L)
    (le : ∀ P : p.Point i, ∀ j ∈ w, ‖P (a j)‖ ≤ 1)
    (lt : ∀ P : p.Point i, ‖∑ j ∈ w, T.lift j * P (a j)‖ < 1)
    (P : p.Point i) (j) (hj : j ∈ w) :
    ‖P (a j)‖ < 1 := by
  rw [(red_self (le P j hj)).lt]
  refine LS.orbit (modest_kq q) q.val q.property.pos wash.toRingHom T.r.linearIndependent w
    (fun j => red (P (a j))) ?_ j hj
  intro σ hσ
  obtain ⟨Q,e⟩ := P.wave hσ
  exact (Red.sum fun j hj => (T.good j).mul ⟨le Q j hj,e _⟩).lt.mp (lt Q)

private lemma bound (T : Roller q) (w : Finset T.J) (a : T.J → L)
    (le : ∀ P : p.Point i, ‖∑ j ∈ w, T.lift j * P (a j)‖ ≤ 1)
    (P : p.Point i) (j) (hj : j ∈ w) :
    ‖P (a j)‖ ≤ 1 := by
  by_contra! h
  obtain ⟨⟨Q,k⟩,hm,H⟩ := (Finset.univ ×ˢ w).exists_max_image (fun x => ‖(x.1 : p.Point i) (a x.2)‖)
    ⟨(P,j),by simp [hj]⟩
  obtain ⟨c,hc⟩ := VertexLift.level p Q.gauss_s (a k)
  let d := algebraMap _ (ProbeField q) c
  have de : ‖d‖ = ‖Q (a k)‖ := by unfold d; rw [← from_arch q _ c,norm_algebraMap',hc]; rfl
  have m (P : p.Point i) (j) (hj : j ∈ w) : ‖P (a j)‖ ≤ ‖d‖ :=
    (H (P,j) (by simp [hj])).trans_eq de.symm
  have ds := h.trans_le (m P j hj)
  have dp := one_pos.trans ds
  let b (j) := a j * algebraMap _ L c⁻¹
  have e (P : p.Point i) (j) : P (b j) = P (a j) / d := by
    simp [b,P.arch,map_inv₀,div_eq_mul_inv,d]
  suffices ‖Q (b k)‖ < 1 by rw [e,norm_div,← de,div_self dp.ne'] at this; exact lt_irrefl _ this
  refine strict T w _ ?_ ?_ _ _ (Finset.mem_product.mp hm).2
  · intro P j hj
    rw [e,norm_div]
    exact (div_le_one dp).mpr (m P j hj)
  · intro P
    simp only [e,← mul_div_assoc,← Finset.sum_div,norm_div]
    exact (div_lt_one dp).mpr ((le P).trans_lt ds)

open Filter in
private lemma approx (T : Roller q) {u : p.Point i → ProbeField q} (hu : Over (B q) u) :
    ∃ (w : Finset T.J) (a : T.J → L), ∀ P : p.Point i,
      ‖u P - ∑ j ∈ w, T.lift j * P (a j)‖ < 1 := by
  classical
  obtain ⟨f⟩ := (inferInstance : Nonempty (p.Frame q))
  obtain ⟨C,hc⟩ := f.bound_exists
  choose x xm he using fun n =>
    T.approx (f.coord_mem hu FB (rigidB q).modest n) (div_pos one_pos hc.pos)
  obtain ⟨w,hw⟩ := (eventually_all.mpr fun n => T.expand (xm n)).exists
  choose b hb using hw
  choose a ha using fun j => f.expand_F (i := i) (fun n => (b n j).property)
  refine ⟨w,a,fun P => ?_⟩
  suffices ∑ j ∈ w, T.lift j * P (a j) = f.expand x P from
    this.symm ▸ hc.approx one_pos he P
  simp only [← ha,Frame.expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,hb]

lemma Captured.sum {P : p.Point i} {ι : Type} {f : ι → ProbeField q} {w : Finset ι}
    (hf : ∀ j ∈ w, Captured K P (f j)) :
    Captured K P (∑ j ∈ w, f j) :=
  fun _ hh c => (map_sum ..).trans (Finset.sum_congr rfl fun _ hj => hf _ hj _ hh c)

/-- Residual expression, robust under sweeping by inertia. -/
lemma Over.residual {u : p.Point i → ProbeField q}
    (hu : Over (B q) u) (le : ∀ P, ‖u P‖ ≤ 1) :
    ∃ (J : Type) (w : Finset J) (r : J → Surf q) (a : J → L),
      ∀ (P : p.Point i) (σ : Gq q), σ ∈ Iq q → ∀ h, Sweeps σ h →
      red (h (u P)) = ∑ j ∈ w, wash (r j) * red (h (P (a j))) := by
  obtain ⟨T⟩ := (inferInstance : Nonempty (Roller q))
  obtain ⟨w,a,ha⟩ := approx T hu
  refine ⟨_,w,T.r,a,fun P _ hi h hh => ?_⟩
  have z (P) := NA.le ((norm_sub_rev _ _).trans_le (ha P).le) (le P)
  have cp (j) : Captured (B q) P (P (a j)) := .pt _
  let y := ∑ j ∈ w, T.lift j * P (a j)
  have cy : Captured (B q) P y :=
    .sum fun _ _ => .mul (.const (EB (T.mem _))) (cp _)
  have close : ‖h y - h (u P)‖ < 1 := by
    rw [norm_sub_rev,← map_sub,((hu.captured P).sub cy).normB hh.steady]
    exact ha P
  refine (Red.congr ?_ close).eq
  unfold y
  rw [map_sum]
  refine Red.sum fun j hj => ?_
  rw [map_mul]
  exact .mul ⟨(hh.steady _ (EB (T.mem j))).trans_le (T.good j).le,
      (hh.runs.red_E hi (T.mem j)).trans (T.good j).eq⟩
    (red_self (((cp j).normB hh.steady).trans_le (bound T w a z P j hj)))

lemma Over.simple {u : p.Point i → ProbeField q} (hu : Over (B q) u)
    (le : ∀ P, ‖u P‖ ≤ 1) :
    ∃ (J : Type) (w : Finset J) (r : J → Surf q) (a : J → L),
      ∀ P, red (u P) = ∑ j ∈ w, wash (r j) * red (P (a j)) :=
  let ⟨_,_,_,_,h⟩ := hu.residual le
  ⟨_,_,_,_,fun P => h P 1 (one_mem _) 1 (Sweeps.one_iff.mpr Fixes.one)⟩

end Projects

lemma Widget.Prox.red_pt {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
    {v : Widget q L} {T : Type*} {f g : T → L}
    (h : v.Prox f g) (a) :
    red (v.pt (f a)) = red (v.pt (g a)) := by
  by_cases le : v (f a) ≤ 1
  · rw [red_eq,← map_sub,v.norm_pt]
    · exact h.near _ le
    · rwa [v.norm_pt]
    · rwa [v.norm_pt,← h.norm]
  · rw [red_out (by rwa [v.norm_pt]),red_out (by rwa [v.norm_pt,← h.norm])]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
