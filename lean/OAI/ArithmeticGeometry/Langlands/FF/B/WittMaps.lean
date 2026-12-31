module

public import OAI.ArithmeticGeometry.Langlands.FF.Witt

/-!
# Maps on Witt images
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.B

open NumberTheory.Langlands

open Filter Topology

open NumberTheory.Langlands.Witt

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {S : Type} [NormedCommRing S] [NormOneClass S] [NormPowClass S]
  [IsUltrametricDist S] [CharP S p] [PerfectRing S p]
variable {I J : Region}
variable [WittData]

section
variable {c : ℝ} {f : R →+* S} {hf : ∀ x, ‖f x‖ ≤ ‖x‖ ^ c} {h : Region.Fits c I J}

lemma transport_embed (x : base p R I) (y : base p S J)
    (e : ∀ i, f (x.val.digit i) = y.val.digit i) :
    transport p c f hf h (embed p R I x) = embed p S J y := by
  refine ((hasSum_embed x).map _ continuous_transport).unique ?_
  convert hasSum_embed y using 1
  ext i
  rw [Function.comp_apply, map_smul,
    transport_teich _ (fun hp => mem_base.mp x.2 hp i), e]

lemma transport_ofBounded {hi : ¬ I.plus} (x : Bounded p R) :
    transport p c f hf h (ofBounded p R hi x) =
      ofBounded p S (mt h.2 hi) (Bounded.transport p h.pos f hf x) :=
  transport_embed _ _ (fun _ => (Bounded.digit_transport h.pos f hf x _).symm)

lemma transport_ofLaurent' (x : Laurent p (unitBall R)) (y : Laurent p (unitBall S))
    (e : ∀ i, f (x.digit i) = (y.digit i).val) :
    transport p c f hf h (ofLaurent p R I x) = ofLaurent p S J y := by
  unfold ofLaurent
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  refine transport_embed _ _ fun i => ?_
  change f ((Bounded.of x).digit i) = (Bounded.of y).digit i
  rw [Bounded.digit_of, Bounded.digit_of, e]

lemma transport_ofLaurent (g : unitBall R →+* unitBall S)
    (e : ∀ x : unitBall R, f x = (g x).val) (x : Laurent p (unitBall R)) :
    transport p c f hf h (ofLaurent p R I x) = ofLaurent p S J (Laurent.map g x) :=
  transport_ofLaurent' _ _ (fun _ => by rw [Laurent.digit_map, e])

lemma transport_ofWitt (g : unitBall R →+* unitBall S)
    (e : ∀ x : unitBall R, f x = (g x).val) (x : WittVector p (unitBall R)) :
    transport p c f hf h (ofWitt p R I x) = ofWitt p S J (WittVector.map g x) := by
  rw [← ofLaurent_of, transport_ofLaurent g e, Laurent.map_of, ofLaurent_of]

end

section
variable {h : J ≤ I}

lemma res_ofBounded {hi : ¬ I.plus} (x : Bounded p R) :
    res p R h (ofBounded p R hi x) = ofBounded p R (mt h.2 hi) x :=
  transport_embed _ _ (fun _ => rfl)

lemma res_ofLaurent (x : Laurent p (unitBall R)) :
    res p R h (ofLaurent p R I x) = ofLaurent p R J x :=
  transport_ofLaurent' _ _ (fun _ => rfl)

lemma res_ofWitt (x : WittVector p (unitBall R)) :
    res p R h (ofWitt p R I x) = ofWitt p R J x :=
  res_ofLaurent _

end

section
variable {f : R →+* S} {hf : ∀ x, ‖f x‖ ≤ ‖x‖}

lemma map_ofBounded {hi : ¬ I.plus} (x : Bounded p R) :
    map p I f hf (ofBounded p R hi x) =
      ofBounded p S hi (Bounded.transport p one_pos f (by simpa using hf) x) :=
  transport_ofBounded x

lemma map_ofLaurent (x : Laurent p (unitBall R)) :
    map p I f hf (ofLaurent p R I x) =
      ofLaurent p S I (Laurent.map (unitBall.map f hf) x) :=
  transport_ofLaurent _ (fun _ => rfl) x

lemma map_ofWitt (x : WittVector p (unitBall R)) :
    map p I f hf (ofWitt p R I x) =
      ofWitt p S I (WittVector.map (unitBall.map f hf) x) :=
  transport_ofWitt _ (fun _ => rfl) x

end

variable {n : ℤ} {h : Region.Fits ((p : ℝ) ^ n) I J}

lemma phi_ofBounded {hi : ¬ I.plus} (x : Bounded p R) :
    phi p R n h (ofBounded p R hi x) =
      ofBounded p R (mt h.2 hi) (Bounded.transport p h.pos (frobeniusEquiv R p ^ n).toRingHom
        (fun _ => (norm_frobenius ..).le) x) :=
  transport_ofBounded x

omit [Theory] [WittData] in
private lemma comm_zpow {X Y : Type*} [CommRing X] [CommRing Y]
    (f : X ≃+* X) (g : Y ≃+* Y) (j : X → Y) (e : ∀ x, g (j x) = j (f x))
    (n : ℤ) (x : X) : (g ^ n) (j x) = j ((f ^ n) x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, RingAut.mul_apply, RingAut.mul_apply,
      ih, e]
  | pred m ih =>
    apply g.injective
    rw [e, ← RingAut.mul_apply, ← RingAut.mul_apply]
    rwa [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      mul_inv_cancel_left, mul_inv_cancel_left]

lemma phi_ofLaurent (x : Laurent p (unitBall R)) :
    phi p R n h (ofLaurent p R I x) = ofLaurent p R J ((Laurent.frob ^ n) x) := by
  unfold phi
  refine transport_ofLaurent' _ _ fun i => comm_zpow Laurent.frob (frobeniusEquiv R p)
    (fun x => (x.digit i).val) ?_ n x
  intro y
  rw [Laurent.digit_frob, frobeniusEquiv_def]; rfl

lemma phi_ofWitt (x : WittVector p (unitBall R)) :
    phi p R n h (ofWitt p R I x) = ofWitt p R J ((Witt.frob ^ n) x) := by
  rw [← ofLaurent_of, phi_ofLaurent,
    comm_zpow Witt.frob Laurent.frob Laurent.of Witt.laurent_frob_of, ofLaurent_of]

lemma frob_ofLaurent (x : Laurent p (unitBall R)) :
    frob p R (ofLaurent p R .allPlus x) = ofLaurent p R .allPlus (Laurent.frob x) := by
  rw [frob_apply, phi_ofLaurent, zpow_one]

lemma frob_ofWitt (x : WittVector p (unitBall R)) :
    frob p R (ofWitt p R .allPlus x) = ofWitt p R .allPlus (Witt.frob x) := by
  rw [frob_apply, phi_ofWitt, zpow_one]

end OAI.ArithmeticGeometry.Langlands.FF.B
