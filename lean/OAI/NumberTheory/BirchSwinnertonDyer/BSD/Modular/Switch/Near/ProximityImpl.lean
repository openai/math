module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Brief.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Matching.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Torsion proximity proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Filter Topology

namespace BSD.Modular.Switch

namespace Near

section

open AlgebraicGeometry CategoryTheory

variable {R : Type} [CommRing R]

lemma proper_tors (G : GS R) [IsProper G.scheme.hom] (n : ℕ) :
    IsProper (G.tors n).scheme.hom := by
  let f := GS.NatHom.scheme (n • 𝟙 G)
  have : IsProper (f.left ≫ G.scheme.hom) := by rw [Over.w]; infer_instance
  exact GS.ker_prop _ @IsProper (IsProper.of_comp f.left G.scheme.hom)

lemma good (W : WeierstrassCurve R) [W.IsElliptic] (n : ℕ) (hn : IsUnit (n : R)) :
    Etale ((Cubic.grp W).tors n).scheme.hom ∧
      IsFinite ((Cubic.grp W).tors n).scheme.hom := by
  have : IsProper (Cubic.grp W).scheme.hom := by
    unfold GS.scheme
    rw [Cubic.grp_space]
    infer_instance
  have : (Cubic.grp W).IsSmooth := by
    refine ⟨(Cubic.grp W).model, ?_⟩
    change Smooth (Cubic.grp W).space.scheme.hom
    rw [Cubic.grp_space]
    have := (Cubic.space_good W).1
    exact SmoothOfRelativeDimension.smooth 1 _
  have e := (Cubic.grp W).tors_etale hn
  have := Krull.lqf_unramified ((Cubic.grp W).tors n).scheme.hom
  have := proper_tors (Cubic.grp W) n
  exact ⟨e, IsFinite.of_isProper_of_locallyQuasiFinite _⟩

end

variable {L I : Type} [NormedField L]
variable (k : ℚ →+* L) (u : Ultrafilter I) (e : I)

def seqs : Subring (I → ℚ) where
  carrier := {s | Tendsto (fun i => k (s i)) u (𝓝 (k (s e)))}
  zero_mem' := tendsto_const_nhds
  one_mem' := tendsto_const_nhds
  add_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.add_apply,map_add]
    exact fun h h' => Tendsto.add h h'
  neg_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.neg_apply,map_neg]
    exact fun h => Tendsto.neg h
  mul_mem' := by
    simp only [_root_.Set.mem_ofPred_eq, Pi.mul_apply,map_mul]
    exact fun h h' => Tendsto.mul h h'

def ev (i : I) : seqs k u e →+* ℚ :=
  (Pi.evalRingHom (fun _ => ℚ) i).comp (seqs k u e).subtype

lemma seq_unit (x : seqs k u e) (hx : ∀ i, ev k u e i x ≠ 0) : IsUnit x := by
  have h : Tendsto (fun i => k ((x.val i)⁻¹)) u (𝓝 (k ((x.val e)⁻¹))) := by
    simp only [map_inv₀]
    exact Tendsto.inv₀ x.prop ((map_ne_zero k).mpr (hx e))
  exact IsUnit.of_mul_eq_one ⟨_,h⟩ (Subtype.ext (funext fun i => mul_inv_cancel₀ (hx i)))

lemma grp_congr (W V : WeierstrassCurve ℚ) [W.IsElliptic] [V.IsElliptic] (h : W = V) :
    Cubic.grp W = Cubic.grp V := by subst V; rfl

theorem varying [IsAlgClosed L] (n : ℕ) (hn : 0 < n) (D : I → Brief ℚ)
    (ha : Tendsto (fun i => k (D i).a) u (𝓝 (k (D e).a)))
    (hb : Tendsto (fun i => k (D i).b) u (𝓝 (k (D e).b))) :
    ∀ᶠ i in u, ∃ t : ((D e).ec.tors n).pt k ≃+ ((D i).ec.tors n).pt k,
      ∀ σ : L →+* L, Isometry σ →
        ∀ (h : σ.comp k = k) p,
          ((D i).ec.tors n).map σ h (t p) = t (((D e).ec.tors n).map σ h p) := by
  let W : WeierstrassCurve (seqs k u e) :=
    ⟨0,0,0,⟨fun i => (D i).a, ha⟩,⟨fun i => (D i).b,hb⟩⟩
  have hW (i : I) : W.map (ev k u e i) = (D i).curve := by
    ext <;> simp [W,Brief.curve] <;> rfl
  have : W.IsElliptic := ⟨seq_unit k u e _ fun i => by
    rw [← W.map_Δ, hW, Brief.curve_Δ]; exact (D i).Δ_ne⟩
  obtain ⟨he,hf⟩ := good W n (seq_unit k u e _ fun i => by rw [map_natCast]; positivity)
  have bc (i : I) : ((Cubic.grp W).tors n).bc (ev k u e i) = (D i).ec.tors n := by
    rw [GS.bc_tors,Cubic.grp_bc,grp_congr _ _ (hW i)]
    rfl
  let : NeZero (n : L) := ⟨by rw [← map_natCast k]; exact (map_ne_zero k).mpr (by positivity)⟩
  have (i : I) : Finite (((D i).ec.tors n).pt k) := (D i).ec.finite_ntors k n
  have card (i : I) : Nat.card (((D i).ec.tors n).pt k) = n^2 := by
    refine ((D i).ec.card_ntors k n).trans ?_
    rw [(D i).ec.dim_eq_one, mul_one]
  exact Matching.transport u _ _ (fun i => (D i).ec.tors n) (bc e) bc k
    (fun r => r.prop) (fun i => (Finite.card_eq.mp ((card e).trans (card i).symm)).some)

theorem ball [IsAlgClosed L] (E : Brief ℚ) (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Brief ℚ, ‖k E.a - k D.a‖ < ε → ‖k E.b - k D.b‖ < ε →
    ∃ t : (E.ec.tors n).pt k ≃+ (D.ec.tors n).pt k, ∀ σ : L →+* L, Isometry σ →
      ∀ (h : σ.comp k = k) p,
        (D.ec.tors n).map σ h (t p) = t ((E.ec.tors n).map σ h p) := by
  let f : Brief ℚ → L × L := fun D => (k D.a,k D.b)
  suffices ∀ᶠ D in comap f (𝓝 (f E)),
      ∃ t : (E.ec.tors n).pt k ≃+ (D.ec.tors n).pt k, ∀ σ : L →+* L, Isometry σ →
        ∀ (h : σ.comp k = k) p,
          (D.ec.tors n).map σ h (t p) = t ((E.ec.tors n).map σ h p) by
    obtain ⟨s,hs,h⟩ := mem_comap.mp this
    obtain ⟨ε,hε,h'⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨ε,hε,fun D a b => @h D (h' ?_)⟩
    rw [Metric.mem_ball,dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_lt a b
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  have h := tendsto_iff_comap.mpr hu
  exact varying k u E n hn id h.fst_nhds h.snd_nhds

open scoped LocalNorm

theorem proximity (E : Brief ℚ) (q : Nat.Primes) (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Brief ℚ, ‖(E.a : ℚ_[q]) - D.a‖ < ε → ‖(E.b : ℚ_[q]) - D.b‖ < ε →
    ∃ f : Tor E.ec n ≃+ Tor D.ec n, ∀ (g : Gq q) x y,
      y.val = loc q g • x.val → (f y).val = loc q g • (f x).val := by
  let k := algebraMap ℚ (AlgebraicClosure ℚ)
  let ι : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ_[q] :=
    (ratPlace q).prolong.toRingHom
  let : NormedField (AlgebraicClosure ℚ) :=
    NormedField.induced _ _ ι ι.injective
  have hi (x y : ℚ) : ‖k x - k y‖ = ‖(x : ℚ_[q]) - y‖ := by
    change ‖ι _‖ = _
    rw [map_sub, ← RingHom.comp_apply, ← RingHom.comp_apply,
      Subsingleton.elim (ι.comp k)
        ((algebraMap ℚ_[q] _).comp (algebraMap ℚ ℚ_[q])),
      RingHom.comp_apply,RingHom.comp_apply,← map_sub,norm_algebraMap']
    simp
  obtain ⟨ε,hε,h⟩ := ball k E n hn
  refine ⟨ε,hε,fun D a b => ?_⟩
  obtain ⟨t,ht⟩ := h D (by rwa [hi]) (by rwa [hi])
  refine ⟨t,fun g x y hy => ?_⟩
  let σ := (loc q g).toAlgHom.toRingHom
  have hiso : Isometry σ := by
    have hiσ (z) : ι (σ z) = g (ι z) :=
      Place.loc_apply (.finite (ratPlace q)) g z
    rw [isometry_iff_dist_eq]
    intro v w
    rw [dist_eq_norm,dist_eq_norm, ← map_sub]
    change ‖ι (σ _)‖ = ‖ι _‖
    rw [hiσ]
    exact GalAbs.norm_apply _ _
  have c : σ.comp k = k := Subsingleton.elim _ _
  have a : ((E.ec.tors n).map σ c x) = y := Subtype.ext hy.symm
  have b := ht σ hiso c x
  rw [a] at b
  exact congrArg Subtype.val b.symm

end Near

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
