module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.DGAcyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.dgCot.DGQI

/-!
# Acting on raw cotensor in the derived category

With one input fixed, cotensor is a RawOp, hence has an action in D on
clean objects. These include all termwise divisible complexes. In fact
only the target of the arrow has to be clean, which is useful for naturality
of the comparison from raw to derived cotensor.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory Plate

variable {X Y : Land} {p : Nat.Primes}
variable {A A' A'' B B' B'' : Box X}

theorem qi_infIn (A : Box X) : A.infIn.QI 0 :=
  ⟨closed_infIn A, fun _ => qi_expandIn _⟩

instance (A : Box X) : IsIso (dcl A.infIn) :=
  (qi_infIn A).iso

theorem Inj.divisible (h : A.Inj) : A.IsDivisible := by
  obtain ⟨r,hr⟩ := h.extend A.closed_infIn.deg A.monic_infIn (rid A)
  intro x
  refine (A.divisible_inflate x).of_surjective (f := r x) ?_
  intro a
  exact ⟨A.infIn x a, congrArg (fun s : A.raw A => s x a) hr⟩

theorem divisible_resolve (A : Box X) : A.resolve.IsDivisible :=
  A.inj_resolve.divisible

theorem stalk_bddBelow (A : Box X) (x) : (A.stalk x).BddBelow :=
  A.bdd.imp fun _ h => h x

/-- Terms p-divisible modulo primary elements. -/
@[expose] def IsDivMod (p : Nat.Primes) (A : Box X) : Prop :=
  ∀ x, DivMod p (A.stalk x)

theorem IsDivisible.divMod (h : A.IsDivisible) : A.IsDivMod p :=
  fun x => (h x).divMod

theorem RawPrimary.divMod (h : A.RawPrimary p) : A.IsDivMod p :=
  fun x => (h x).divMod

namespace boxdot

variable {u : A.raw A'} {v : B.raw B'}

private theorem hr (hu : u.Closed 0) (x) :
    (closed_whiskerRight (p := p) (B := B) hu).hom x =
      dgCot.whiskerRightHom p _ (hu.hom x) := by
  refine DFunLike.ext _ _ (fun z => ?_)
  refine Eq.trans ?_
    (dgCot.whiskerRightHom_apply (p := p) (B := B.stalk x) (hu.hom x) z).symm
  simp [RawMap.Closed.hom,whiskerRight_apply]
  rfl

private theorem hl (hv : v.Closed 0) (x) :
    (closed_whiskerLeft (p := p) (A := A) hv).hom x =
      dgCot.whiskerLeftHom p _ (hv.hom x) := by
  refine DFunLike.ext _ _ (fun z => ?_)
  refine Eq.trans ?_
    (dgCot.whiskerLeftHom_apply (p := p) (A := A.stalk x) (hv.hom x) z).symm
  simp [RawMap.Closed.hom,whiskerLeft_apply]
  rfl

theorem qi_whiskerRight (a : A.IsDivisible) (a' : A'.IsDivisible) (hu : u.QI 0) :
    (whiskerRight p B u).QI 0 := by
  refine ⟨closed_whiskerRight hu.closed,fun x => ?_⟩
  rw [hr hu.closed]
  exact dgCot.qi_whiskerRight (stalk_bddBelow ..) (stalk_bddBelow ..)
    (a x) (a' x) (hu.bij x)

theorem qi_whiskerLeft (b : B.IsDivisible) (b' : B'.IsDivisible) (hv : v.QI 0) :
    (whiskerLeft p A v).QI 0 := by
  refine ⟨closed_whiskerLeft hv.closed,fun x => ?_⟩
  rw [hl hv.closed]
  exact dgCot.qi_whiskerLeft (stalk_bddBelow ..) (stalk_bddBelow ..)
    (b x) (b' x) (hv.bij x)

theorem qi_whiskerRight' (a : A.IsDivMod p) (a' : A'.IsDivMod p)
    (b : B.IsDivisible) (hu : u.QI 0) : (whiskerRight p B u).QI 0 := by
  refine ⟨closed_whiskerRight hu.closed,fun x => ?_⟩
  rw [hr hu.closed]
  exact dgCot.qi_whiskerRight' (stalk_bddBelow ..) (stalk_bddBelow ..)
    (a x) (a' x) (b x) (hu.bij x)

theorem qi_whiskerLeft' (b : B.IsDivMod p) (b' : B'.IsDivMod p)
    (a : A.IsDivisible) (hv : v.QI 0) : (whiskerLeft p A v).QI 0 := by
  refine ⟨closed_whiskerLeft hv.closed,fun x => ?_⟩
  rw [hl hv.closed]
  exact dgCot.qi_whiskerLeft' (stalk_bddBelow ..) (stalk_bddBelow ..)
    (b x) (b' x) (a x) (hv.bij x)

variable (p B) in
@[expose] def opR : RawOp (fun A => boxdot p A B) where
  map := whiskerRight p B
  map_rid _ := whiskerRight_rid
  map_comp _ _ := whiskerRight_comp ..

variable (p A) in
@[expose] def opL : RawOp (boxdot p A) where
  map := whiskerLeft p A
  map_rid _ := whiskerLeft_rid
  map_comp _ _ := whiskerLeft_comp ..

theorem cleanR (a : A.IsDivisible) : (opR p B).Clean A :=
  (qi_whiskerRight a A.divisible_resolve A.qi_embed).iso

theorem cleanL (b : B.IsDivisible) : (opL p A).Clean B :=
  (qi_whiskerLeft b B.divisible_resolve B.qi_embed).iso

variable (p B) in
/-- Right whiskering of a derived arrow on raw cotensor.
Used when target divisible. -/
@[expose] def qR :
    (A ⟶ A') →+ (boxdot p A B ⟶ boxdot p A' B) :=
  (opR p B).act

variable (p A) in
/-- Left whiskering of a derived arrow on raw cotensor. -/
@[expose] def qL :
    (B ⟶ B') →+ (boxdot p A B ⟶ boxdot p A B') :=
  (opL p A).act

theorem qR_dcl (a' : A'.IsDivisible) (hu : (A.raw A').Cycle u) :
    qR p B (dcl u) = dcl (whiskerRight p B u) :=
  (opR p B).act_dcl (cleanR a') hu

theorem qL_dcl (b' : B'.IsDivisible) (hv : (B.raw B').Cycle v) :
    qL p A (dcl v) = dcl (whiskerLeft p A v) :=
  (opL p A).act_dcl (cleanL b') hv

@[reassoc] theorem qR_comp (a' : A'.IsDivisible) (a'' : A''.IsDivisible)
    (s : A ⟶ A') (s' : A' ⟶ A'') :
    qR p B (s ≫ s') = qR p B s ≫ qR p B s' :=
  (opR p B).act_comp (cleanR a') (cleanR a'') s s'

@[reassoc] theorem qL_comp (b' : B'.IsDivisible) (b'' : B''.IsDivisible)
    (t : B ⟶ B') (t' : B' ⟶ B'') :
    qL p A (t ≫ t') = qL p A t ≫ qL p A t' :=
  (opL p A).act_comp (cleanL b') (cleanL b'') t t'

theorem qR_id (a : A.IsDivisible) : qR p B (𝟙 A) = 𝟙 _ :=
  (opR p B).act_id (cleanR a)
theorem qL_id (b : B.IsDivisible) : qL p A (𝟙 B) = 𝟙 _ :=
  (opL p A).act_id (cleanL b)

theorem deg_qR {k} {s : A ⟶ A'} (ds : Deg k s) : Deg k (qR p B s) :=
  (opR p B).deg_act ds
theorem deg_qL {k} {t : B ⟶ B'} (dt : Deg k t) : Deg k (qL p A t) :=
  (opL p A).deg_act dt

variable (p B) in
theorem isIso_qR (a : A.IsDivisible) (a' : A'.IsDivisible)
    (s : A ⟶ A') [IsIso s] : IsIso (qR p B s) :=
  (opR p B).isIso_act (cleanR a) (cleanR a') s

variable (p A) in
theorem isIso_qL (b : B.IsDivisible) (b' : B'.IsDivisible)
    (t : B ⟶ B') [IsIso t] : IsIso (qL p A t) :=
  (opL p A).isIso_act (cleanL b) (cleanL b') t

theorem pb_qR (f : Y ⟶ X) (a' : A'.IsDivisible) (s : A ⟶ A') :
    pb f (qR p B s) = qR p (pull f B) (pb f s) := by
  have step {C : Box X} {u : C.raw A'.resolve} (hu : (C.raw _).Cycle u) :
      pb f (qR p B (dcl u)) = qR p (pull f B) (pb f (dcl u)) := by
    rw [qR_dcl A'.divisible_resolve hu,pb_dcl f ((whiskerRight ..).cycle hu),pb_dcl f hu,
      qR_dcl (A'.divisible_resolve.pull f) ((rp f).cycle hu),rp_whiskerRight]
  obtain ⟨u,hu,e⟩ := exists_rep s
  have := isIso_qR p B a' A'.divisible_resolve (dcl A'.embed)
  rw [← cancel_mono (pb f (qR p B (dcl A'.embed))), ← pb_comp,
    ← qR_comp a' A'.divisible_resolve, ← e, step hu, step A'.closed_embed.cyc,
    ← qR_comp (a'.pull f) (A'.divisible_resolve.pull f),e,pb_comp]

theorem pb_qL (f : Y ⟶ X) (a' : A'.IsDivisible) (s : A ⟶ A') :
    pb f (qL p B s) = qL p (pull f B) (pb f s) := by
  have step {C : Box X} {u : C.raw A'.resolve} (hu : (C.raw _).Cycle u) :
      pb f (qL p B (dcl u)) = qL p (pull f B) (pb f (dcl u)) := by
    rw [qL_dcl A'.divisible_resolve hu,pb_dcl f ((whiskerLeft ..).cycle hu),pb_dcl f hu,
      qL_dcl (A'.divisible_resolve.pull f) ((rp f).cycle hu),rp_whiskerLeft]
  obtain ⟨u,hu,e⟩ := exists_rep s
  have := isIso_qL p B a' A'.divisible_resolve (dcl A'.embed)
  rw [← cancel_mono (pb f (qL p B (dcl A'.embed))), ← pb_comp,
    ← qL_comp a' A'.divisible_resolve, ← e, step hu, step A'.closed_embed.cyc,
    ← qL_comp (a'.pull f) (A'.divisible_resolve.pull f),e,pb_comp]

private theorem q_raw {i j : ℤ}
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (hu : u.Closed i) (hv : v.Closed j) :
    qR p B (dcl u) ≫ qL p A' (dcl v) =
      tw (i*j) (qL p A (dcl v) ≫ qR p B' (dcl u)) := by
  simp only [qR_dcl a' hu.cyc,qL_dcl b' hv.cyc]
  rw [← (closed_whiskerLeft hv).dcl_comp (closed_whiskerRight hu),
    ← (closed_whiskerRight hu).dcl_comp (closed_whiskerLeft hv),
    exchange hu.deg hv.deg,dcl_tw]

private theorem q_half {i j : ℤ} {s : A ⟶ A'}
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (ds : Deg i s) (hv : v.Closed j) :
    qR p B s ≫ qL p A' (dcl v) =
      tw (i*j) (qL p A (dcl v) ≫ qR p B' s) := by
  obtain ⟨u,hu,e⟩ := ds.exists_rep
  have := isIso_qR p B' a' A'.divisible_resolve (dcl A'.embed)
  have comm := q_raw (p := p) A'.divisible_resolve b' A'.closed_embed hv
  simp at comm
  rw [← cancel_mono (qR p B' (dcl A'.embed)), Category.assoc, tw_comp, Category.assoc,
    ← comm, ← qR_comp_assoc a' A'.divisible_resolve,
    ← qR_comp a' A'.divisible_resolve, ← e]
  exact q_raw A'.divisible_resolve b' hu hv

variable {s : A ⟶ A'} {t : B ⟶ B'}

theorem q_exchange {i j : ℤ}
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (ds : Deg i s) (dt : Deg j t) :
    qR p B s ≫ qL p A' t =
      tw (i*j) (qL p A t ≫ qR p B' s) := by
  obtain ⟨v,hv,e⟩ := dt.exists_rep
  have := isIso_qL p A' b' B'.divisible_resolve (dcl B'.embed)
  have comm := q_half (p := p) a' B'.divisible_resolve ds B'.closed_embed
  simp at comm
  rw [← cancel_mono (qL p A' (dcl B'.embed)),Category.assoc,tw_comp,Category.assoc,
    comm, ← qL_comp b' B'.divisible_resolve, ← qL_comp_assoc b' B'.divisible_resolve, ← e]
  exact q_half a' B'.divisible_resolve ds hv

@[reassoc] theorem q_exchange_s
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (ds : Deg 0 s) (t : B ⟶ B') :
    qR p B s ≫ qL p A' t = qL p A t ≫ qR p B' s := by
  induction t using hom_induction with
  | deg _ _ dt => rw [q_exchange a' b' ds dt]; simp
  | add => simp [*]

@[reassoc] theorem q_exchange_t
    (a' : A'.IsDivisible) (b' : B'.IsDivisible)
    (s : A ⟶ A') (dt : Deg 0 t) :
    qR p B s ≫ qL p A' t = qL p A t ≫ qR p B' s := by
  induction s using hom_induction with
  | deg _ _ ds => rw [q_exchange a' b' ds dt]; simp
  | add => simp [*]

end boxdot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
