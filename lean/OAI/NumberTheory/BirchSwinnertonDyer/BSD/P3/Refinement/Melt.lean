module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Role
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Buoyancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.Squeeze

/-!
Local seam vs. diagonal factor in both directions, with slack, in phase
sectors at any state with x and y live. Also the layer-horizontal consequence
of killing a uniformizer difference.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Timepiece.Escapement _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)
  {i j : I}

open Filter
open scoped Cut

variable (ne : i ≠ j) (r q : WeilGroup p) (b : Atom p)
  {m : ℕ → Prof p} (h : b.Melting m)
  (D : Cut (Duration p)) {c : ℝ}

open Current Timepiece.Q

omit [LinearOrder I] in
private lemma bound :
    ∃ N : ℕ, ∀ (s : State p I), s.Live i → (s.rim i).depth ≤ D.val →
      QSlot.Killed (QSlot ((M.fplus 1).mat B) s.box.pins) (expPin p i N) := by
  obtain ⟨N,hN⟩ := exists_durationPin_le_expPin_nat (S:=Seam) i D
  exact ⟨N, fun s live le => (QSlot.killed _ (s.box.pin_mem live)).mono
    (((durationPin_le i).mpr le).trans hN)⟩

private lemma cool : (M.pairLayer 1 B ne).Calm :=
  (M.pair_buoyant 1 B ne).toCalm

include h ne

lemma flake_upper (hc : 0 ≤ c) (lt : c < 1) :
    ∀ᶠ n in atTop, ∀ {s : State p I} (hx : s.Live i) (hy : s.Live j),
      (s.rim i).depth ≤ D.val →
      ∀ U V, MeasurableSet U → MeasurableSet V →
      (s.rim i).depth.Supported U → (s.rim j).depth.Supported V →
      ∀ E : Cut Seam, E.val.Compact →
        (∀ φ ∈ U, ∀ ψ ∈ V, ∀ w,
          strength ⟨0,r⟩ ⟨0,q⟩ E.val φ ψ w ≤ c * outProf (m n) w) →
        ∀ {t} (f : t ≤ s), t.box = s.box → t.tw = s.tw - (seamCut i j E).val →
          imageSubobject (M.flake B r q hx hy b).coeHom ≤
            imageSubobject ((M.drama 1).arr B f) := by
  obtain ⟨N,hN⟩ := bound (i:=i) M B D
  have pos := b.fee_pos r q
  have slack : c * b.fee r q < b.fee r q := (mul_lt_mul_of_pos_right lt pos).trans_eq (one_mul _)
  obtain ⟨K,hK⟩ := squeeze_upper (cool M B ne) _ _ _ _ (by simp) N (mul_nonneg hc pos.le) slack
  filter_upwards [h.halo _ r q K] with n hn
  obtain ⟨W,k,w⟩ := hn
  intro s hx hy dep U V mu mv hu hv E cp le t f box step
  have proj := M.read_sector B ne hx hy mu mv hu hv
  refine M.read_upper B ne r q hx hy b proj f box step
    (hK _ k _ (hN s hx dep) _ cp _ (mu.prod mv) ?_)
  have hp : 0 < (p : ℝ)^r.deg := zpow_pos (by exact_mod_cast p.2.pos) _
  refine Eventually.of_forall fun ⟨φ,ψ⟩ h a => ?_
  obtain ⟨w₀,rfl⟩ := (Atom.label r q).surjective a
  rw [← mul_le_mul_iff_right₀ hp, w c hc, ← Atom.label_strength]
  exact le _ h.1 _ h.2 w₀

lemma flake_lower (lt : 1 < c) :
    ∀ᶠ n in atTop, ∀ {s : State p I} (hx : s.Live i) (hy : s.Live j),
      (s.rim i).depth ≤ D.val →
      ∀ U V, MeasurableSet U → MeasurableSet V →
      (s.rim i).depth.Supported U → (s.rim j).depth.Supported V →
      ∀ E : Cut Seam, E.val.Compact →
        (∀ φ ∈ U, ∀ ψ ∈ V, ∀ w,
          c * outProf (m n) w ≤ strength ⟨0,r⟩ ⟨0,q⟩ E.val φ ψ w) →
        ∀ {t} (f : t ≤ s), t.box = s.box → t.tw = s.tw - (seamCut i j E).val →
          imageSubobject ((M.drama 1).arr B f) ≤
            imageSubobject (M.flake B r q hx hy b).coeHom := by
  obtain ⟨N,hN⟩ := bound (i:=i) M B D
  have pos := b.fee_pos r q
  have hc : 0 ≤ c := (zero_lt_one.trans lt).le
  have slack : b.fee r q < c * b.fee r q := by simpa using mul_lt_mul_of_pos_right lt pos
  obtain ⟨K,hK⟩ := squeeze_lower (cool M B ne) _ _ _ _ (by simp) N slack
  filter_upwards [h.halo _ r q K] with n hn
  obtain ⟨W,k,w⟩ := hn
  intro s hx hy dep U V mu mv hu hv E cp le t f box step
  have proj := M.read_sector B ne hx hy mu mv hu hv
  refine M.read_lower B ne r q hx hy b proj f box step
    (hK _ k _ (hN s hx dep) _ cp _ (mu.prod mv) ?_)
  have hp : 0 < (p : ℝ)^r.deg := zpow_pos (by exact_mod_cast p.2.pos) _
  refine Eventually.of_forall fun ⟨φ,ψ⟩ h a => ?_
  obtain ⟨w₀,rfl⟩ := (Atom.label r q).surjective a
  rw [← mul_le_mul_iff_right₀ hp, w c hc, ← Atom.label_strength]
  exact le _ h.1 _ h.2 w₀

omit h ne

open Cyc

lemma ψ_loss {s} (hx : State.Live s i) :
    ∃ a, a ≠ 0 ∧ M.ψ B r hx a = 0 := by
  have eq : (Fob.base p).rate = Duration.delta p := by
    apply Lp.ext
    filter_upwards [(Fob.base p).rate_ae, Duration.delta_ae p] with φ h k
    rw [h,k,Fob.dot_base,Phase.delta]
  obtain ⟨n,hn⟩ := Duration.exists_le_exponent_nat (s.rim i).depth
  let y := pFlat p ^ n
  have val : Tilt.v y.val = (n : ℝ) := by
    change Tilt.v ((pFlat p).val ^ n) = _
    rw [AddValuation.map_pow, Common.Hodge.v_pFlat]
    simp
  obtain ⟨x,xv⟩ := r.hatTilt.surjective y
  have ny : y ≠ 0 := ne_zero_of_v val
  refine ⟨x, fun h => ny (by rw [← xv,h,map_zero]), ?_⟩
  nth_rw 1 [← one_mul r]
  rw [ψ_turn,xv]
  apply (M.ψ_time B 1 hx val).short
  change _ ≤ _ • (Fob.base p).rate
  rw [eq]
  exact hn

open scoped IsMulCommutative in
private lemma division {C : Type*} [Ring C] (f g : TiltInt p →+* C)
    (he : ∀ a : k0 p, f (algebraMap _ _ a) = g (algebraMap _ _ a))
    (c : ∀ a b, Commute (f a) (g b))
    (fn : ∃ a, a ≠ 0 ∧ f a = 0)
    (gn : ∃ a, a ≠ 0 ∧ g a = 0)
    {z : TiltInt p} (hz : z ∈ layer b.A.S) :
    g b.y - f b.x ∣
      g ((TiltInt.phi ^ b.a) z) - f (WeilGroup.gal b.σ.val • ((TiltInt.phi ^ b.a) z)) := by
  -- As in `Current.lift_pair`, work in the commutative subring generated by the two images.
  let S := Subring.closure (Set.range f ∪ Set.range g)
  have : IsMulCommutative S := by
    apply Subring.isMulCommutative_closure
    rintro _ (⟨a,rfl⟩|⟨a,rfl⟩) _ (⟨b,rfl⟩|⟨b,rfl⟩) _
    · exact (Commute.all a b).map f
    · exact c _ _
    · exact (c _ _).symm
    · exact (Commute.all a b).map g
  let f' := f.codRestrict S (fun a => Subring.subset_closure (Or.inl ⟨_,rfl⟩))
  let g' := g.codRestrict S (fun a => Subring.subset_closure (Or.inr ⟨_,rfl⟩))
  obtain ⟨x,nx,hx⟩ := fn
  obtain ⟨y,ny,hy⟩ := gn
  have hf : Kills f' := .of_eq_zero nx (Subtype.ext hx)
  have hg : Kills g' := .of_eq_zero ny (Subtype.ext hy)
  rw [Atom.x, ← b.σ.val.hatTilt_inertia (inert.deg_val _),
    ← b.σ.val.hatTilt_inertia (inert.deg_val _)]
  refine map_dvd S.subtype (b.A.delta_dvd (hg.pre_equiv (TiltInt.phi ^ b.a))
    ((hf.pre_equiv b.σ.val.hatTilt).pre_equiv (TiltInt.phi ^ b.a)) ?_ hz)
  intro a
  change g' ((TiltInt.phi ^ b.a) _) = f' (b.σ.val.hatTilt ((TiltInt.phi ^ b.a) _))
  rw [TiltInt.phi_zpow_k0, WeilGroup.hatTilt_k0]
  exact Subtype.ext (he _).symm

include ne

variable {s : State p I} (hx : s.Live i) (hy : s.Live j)

lemma ψ_k0 (a : k0 p) :
    M.ψ B r hx (algebraMap _ _ a) = M.ψ B q hy (algebraMap _ _ a) := by
  rw [← M.read_x B ne r hx hy, ← M.read_y B ne q hx hy, AInf.teich_wk0,
    WeilGroup.hat_wk0, WeilGroup.hat_wk0]
  exact congrArg (M.pairLens B hx hy) ((M.pairLayer 1 B ne).matchW _)

lemma flake_dvd {u : TiltInt p} (hu : u ∈ layer b.A.S) :
    M.flake B r q hx hy b ∣
      M.ψ B q hy ((TiltInt.phi ^ b.a) u) -
      M.ψ B r hx (WeilGroup.gal b.σ.val • ((TiltInt.phi ^ b.a) u)) :=
  division b _ _ (M.ψ_k0 B ne r q hx hy) (M.ψ_commute B r q hx hy)
    (M.ψ_loss B r hx) (M.ψ_loss B q hy) hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
