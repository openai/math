module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TateStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Tint

/-!
# The batch argument

To prove inversion on a pin consisting of a batch of primes, first work
with singleton masks. Their projectors sum back to the identity
(`BatchLocal.sum_proj`), so the single-prime inverses can be assembled.

* `Painted`: Boolean action by CRT projectors.
* `BatchSlot`: such action (by masking, on our slot).
* `BatchLocal`: sum-back argument.
* `Resolvent`: getting inverse up to projector on a slot.
* `BatchSlot` again: apply on representatives,
  including comparison across window steps.
  If the dotted pin is paid (leg invertible there), we get
  inversion.
-/

@[expose] public section
noncomputable section

/-! ## Projection calculus -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Leg

open _root_.CategoryTheory CategoryTheory SharedCat QSlot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Preadditive C] {F : T ⥤ C}
variable {B : Type*} [BooleanAlgebra B]

structure Painted (F : T ⥤ C) (B : Type*) [BooleanAlgebra B] where
  cost : B → Cut T
  cheap : cost ⊥ ≤ 0
  mono : Monotone cost
  charge (a b) : cost (a ⊔ b) ≤ cost a + cost b
  tint (a) : Tint F (cost a) (cost aᶜ)

namespace Painted

variable (P : Painted F B)

def proj (a : B) : End F := (P.tint a).proj

theorem proj_inf (a b : B) : P.proj (a ⊓ b) = P.proj a * P.proj b := by
  refine Tint.proj_mul _ _ _ (P.mono ?_) (P.mono ?_) ?_
  · exact compl_le_compl inf_le_left
  · exact compl_le_compl inf_le_right
  · rw [compl_inf, add_comm]
    exact P.charge ..

theorem proj_top : P.proj ⊤ = 1 :=
  (P.tint ⊤).proj_one (show P.cost _ ≤ 0 by simpa using P.cheap)

private theorem ext_proj {p q r : Cut T} (m : Tint F p q) (n : Tint F p r) (h : q = r) :
    m.proj = n.proj := by cases h; rfl

theorem proj_compl (a : B) : P.proj aᶜ = 1 - P.proj a :=
  (ext_proj _ (P.tint a).symm (by rw [compl_compl])).trans (P.tint a).proj_symm

theorem proj_bot : P.proj ⊥ = 0 := by
  rw [← compl_top, proj_compl, proj_top, sub_self]

theorem proj_sup {a b : B} (h : Disjoint a b) : P.proj (a ⊔ b) = P.proj a + P.proj b := by
  rw [← compl_compl (a ⊔ b), proj_compl, compl_sup, proj_inf, proj_compl, proj_compl]
  rw [sub_mul, mul_sub (P.proj a), ← proj_inf, h.eq_bot, proj_bot, one_mul, mul_one]
  abel

theorem proj_sum {ι : Type*} (m : ι → B) (h : Pairwise fun i j => Disjoint (m i) (m j))
    (s : Finset ι) :
    P.proj (s.sup m) = ∑ i ∈ s, P.proj (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (P.proj_bot).trans Finset.sum_empty.symm
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih]
    exact P.proj_sup (Finset.disjoint_sup_right.mpr fun _ hj => h (by rintro rfl; contradiction))

end Painted
end BSD.P4.Leg

/-! ## Slots for a batch -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat Leg P2 QSlot LegTwist

variable {C : Context} {W V : WX C}

/-- Data specifying a pin slot and leg. -/
structure BatchSlot (W : WX C) where
  a : Fare W.b
  batch : PinBatch W.b.u
  w : W.α → Wrd W.I
  hw : W.Valid w
  i : W.I

namespace BatchSlot

variable (P : BatchSlot W)

abbrev β (x) := Fin (P.batch.n x)

/-- Select part of the pin. -/
abbrev Mask := ∀ x, Finset (P.β x)

def pole (m : P.Mask) : Cut W.P :=
  ⟨P.a.s.val • (⟨_, P.batch.mask_controlled m⟩ : W.P),
    fun x y => mul_nonneg (P.a.s.prop x) (P.batch.mask_nonneg x _ y)⟩

lemma pole_val (m : P.Mask) (x y) :
    (P.pole m).val x y = P.a.s.val x * P.batch.mask x (m x) y := rfl

lemma pole_union {m n : P.Mask} (h : Disjoint m n) :
    P.pole (m ⊔ n) = P.pole m + P.pole n := by
  apply Subtype.ext
  ext x y
  change (P.pole (m ⊔ n)).val x y = (P.pole m).val x y + (P.pole n).val x y
  rw [pole_val, pole_val, pole_val, ← mul_add]
  simp only [PinBatch.mask, Pi.sup_apply]
  rw [show m x ⊔ n x = m x ∪ n x from rfl, Finset.sum_union (Pi.disjoint_iff.mp h x)]
  rfl

lemma pole_apart {m n : P.Mask} (h : Disjoint m n) :
    apart (P.pole m).val (P.pole n).val := by
  intro x
  rw [Pole.apart_def]
  intro y
  rw [pole_val, pole_val]
  exact (Pole.apart_def.mp (P.batch.mask_apart x _ (Pi.disjoint_iff.mp h x)) y).imp
    (fun e => by rw [e, mul_zero]) (fun e => by rw [e, mul_zero])

def take (m : P.Mask) : Cut W.T := pinCut P.i (P.pole m)

open scoped Cut

lemma take_union {m n : P.Mask} (h : Disjoint m n) :
    P.take (m ⊔ n) = P.take m + P.take n := by
  change Unpinned.localPin P.i _ = _
  rw [pole_union _ h, map_add]
  rfl

lemma take_bot : P.take ⊥ = 0 := by
  apply add_left_cancel (a := P.take ⊥)
  rw [← P.take_union disjoint_bot_left, sup_idem, add_zero]

lemma take_mono : Monotone P.take := by
  intro m n h
  rw [← sup_sdiff_cancel_right h, P.take_union disjoint_sdiff_self_right]
  exact le_self_add

lemma take_charge (m n : P.Mask) : P.take (m ⊔ n) ≤ P.take m + P.take n := by
  rw [← sup_sdiff_self_right, P.take_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl (P.take_mono sdiff_le)

/-- Full pin cut. -/
def tray : W.Tray := ⟨P.w, [P.take ⊤]⟩

variable (g : Glass C.R)

abbrev body := P.tray.slotG g

lemma blank : P.tray.BlankG g :=
  ⟨P.hw, regular_singleton.mpr (W.reg_pin g P.hw P.i _)⟩

lemma cr {m n : P.Mask} (h : Disjoint m n) (d) :
    IsIso (inc (QSlot (W.XG g P.w) [P.take m]) (P.take n) d) :=
  ((W.isPMatG g P.hw).toIsSheaf.iso_qslot_iff
    (regular_singleton.mpr (W.reg_pin g P.hw P.i _))).mpr
      ((W.frameG g P.hw).sliced.cr P.i (P.pole_apart h.symm)) d

def paint : Painted (P.body g) P.Mask where
  cost := P.take
  cheap := P.take_bot.le
  mono := P.take_mono
  charge := P.take_charge
  tint m := by
    change Tint (QSlot (W.XG _ _) [P.take ⊤]) _ _
    have h : Disjoint m mᶜ := disjoint_compl_right
    rw [← sup_compl_eq_top (x := m), P.take_union h]
    exact Tint.slot _ (P.cr g h) (P.cr g h.symm)

def leg : Cut W.T := legCut P.i P.a.leg

variable (s : W.Step V)

def step : BatchSlot V where
  a := P.a.reindex s.r s.linLe
  batch := P.batch.reindex s.r s.linLe.lin
  w := s.word P.w
  hw := s.valid P.hw
  i := s.e P.i

def pull (m : P.Mask) : (P.step s).Mask := fun x => m (s.r x)

lemma cut (m : P.Mask) : s.tm.cut (P.take m) = (P.step s).take (P.pull s m) := by
  rw [take, s.tm_pinCut]
  rfl

lemma step_leg : s.tm.cut P.leg = (P.step s).leg := by
  rw [leg, s.tm_legCut]
  rfl

lemma swap : s.MatchTray P.tray (P.step s).tray where
  w := rfl
  ps := by
    simp only [tray, List.map_cons, List.map_nil, P.cut]
    exact List.Perm.refl _

end BatchSlot
end BSD.P4.WX

/-! ## Criterion by local projections -/

namespace BSD.P4.Leg

open _root_.CategoryTheory CategoryTheory Log

variable {I : Type} {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
variable {U V : VP L b S}
variable {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

/-- VP projectors respecting disjoint sums, with locality. -/
structure BatchLocal (U : VP L b S) (β : I → Type)
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (proj : (∀ i, Finset (β i)) → (U ⟶ U)) : Prop where
  top : proj ⊤ = 𝟙 U
  sum {ι : Type} (m : ι → ∀ i, Finset (β i))
      (hd : Pairwise fun i j => Disjoint (m i) (m j)) (s : Finset ι) :
    proj (s.sup m) = ∑ i ∈ s, proj (m i)
  locality (i : I) {m n} : m i = n i → (proj m).raw i = (proj n).raw i

namespace BatchLocal

theorem sum_proj {a} {b'} (A : BatchLocal U β a)
    (B : BatchLocal ((VP.fan β).obj U) (fun i => β i.1) b')
    (eq : ∀ m, b' (fun i => m i.1) = (VP.fan β).map (a m))
    (h : b.Batch β) :
    (VP.adj h).sum (b' (fun i => {i.2})) = 𝟙 U := by
  classical
  refine VP.Hom.ext fun i => ?_
  rw [VP.adj_sum_raw]
  let m (x : β i) (k : I) := if e : i = k then ({e ▸ x} : Finset (β k)) else ∅
  have hd : Pairwise fun x y => Disjoint (m x) (m y) := by
    intro x y ne; apply Pi.disjoint_iff.mpr
    intro k; by_cases e : i = k
    · subst k; simpa [m]
    · simp [m, e]
  have all : Finset.univ.sup m i = ⊤ := by
    rw [Finset.sup_apply]
    refine top_unique (fun x _ => ?_)
    exact Finset.le_sup (f := fun y => m y i) (Finset.mem_univ x) (by simp [m])
  rw [← A.top, ← A.locality i (m := Finset.univ.sup m) all, A.sum m hd, VP.Hom.raw_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [B.locality ⟨i, x⟩ (n := fun p => m x p.1) (by simp [m]), eq]
  rfl

lemma iso {C D : Type*} [Category* C] [Category* D] {X Y : C}
    {p : C ⥤ D} {t : D ⥤ C} (a : BatchAdj p t) (f : X ⟶ Y)
    {e e'} (hu : a.sum e = 𝟙 X) (hv : a.sum e' = 𝟙 Y)
    (h : ∃ g, p.map f ≫ g = e ∧ g ≫ p.map f = e') : IsIso f := by
  obtain ⟨g, rfl, rfl⟩ := h
  refine ⟨a.sum g, ?_, ?_⟩
  · rw [← hu, BatchAdj.sum, BatchAdj.sum, a.diag_nat_assoc, t.map_comp, Category.assoc]
  · rw [← hv, BatchAdj.sum, BatchAdj.sum, t.map_comp]
    simp only [Category.assoc, a.fold_nat]

end BatchLocal
end BSD.P4.Leg

/-! ## Resolvent -/

namespace BSD.P4.Leg

open _root_.CategoryTheory CategoryTheory SharedCat QSlot P2

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D]

def Resolvent {A B : C} (f : A ⟶ B) (a : A ⟶ A) (b : B ⟶ B) : Prop :=
  ∃ g, f ≫ g = a ∧ g ≫ f = b

namespace Resolvent

variable {p q r : Cut T}

omit [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem factor {F G : T ⥤ C} {e : F ⟶ F} (u : F ⟶ G) (v : G ⟶ F)
    (eq : u ≫ v = e) {a b : T} (t : a ⟶ b) (h : IsIso (G.map t)) :
    Resolvent (F.map t) (e.app a) (e.app b) := by
  subst e
  refine ⟨u.app b ≫ inv (G.map t) ≫ v.app a, ?_, ?_⟩
  · rw [u.naturality_assoc, IsIso.hom_inv_id_assoc, NatTrans.comp_app]
  · rw [Category.assoc, Category.assoc, ← v.naturality, IsIso.inv_hom_id_assoc, NatTrans.comp_app]

theorem post {A B : C} {f : A ⟶ B} {a b} (h : Resolvent f a b) (L : C ⥤ D) :
    Resolvent (L.map f) (L.map a) (L.map b) := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨L.map g, (L.map_comp ..).symm, (L.map_comp ..).symm⟩

theorem slot [Abelian C] {F : T ⥤ C}
    (e : Tint (QSlot F [r]) p q) (le : p ≤ r)
    {a b : T} (t : a ⟶ b) {l : Cut T} (gap : a = b - l.val)
    (h : IsIso (increase (QSlot F [p]) l)) :
    Resolvent ((QSlot F [r]).map t) (e.proj.app a) (e.proj.app b) := by
  subst a
  have kills (x) : Kills F [p] ((π F [r] ≫ e.proj).app x) := by
    intro p' h
    obtain rfl := List.mem_singleton.mp h
    rw [NatTrans.comp_app]
    have nat : inc F p' x ≫ (π F [r]).app x = _ ≫ inc (QSlot F [r]) p' x :=
      (π F [r]).naturality _
    rw [← Category.assoc, nat, Category.assoc, e.left, Limits.comp_zero]
  refine factor (shrink F le) (descNat _ _ kills) ?_ t ?_
  · rw [← cancel_epi (π F [r]), shrink, π_res_assoc, π_descNat]
  · change IsIso ((increase (QSlot F [p]) l).app b)
    infer_instance

end Resolvent

variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Abelian C] [Abelian D] {F : C ⥤ D} [F.Additive]
variable {X : Sh I T C} {Y : Sh J U D} {τ : TMap T U}
variable {p q : Cut T} {r s : Cut U}

omit [F.Additive] in
private theorem move (S : Txn F τ X Y) (d : T) (e : τ.cut p = r) :
    ∃ u, F.map (inc (Γ X) p d) ≫ (S.app d).hom = u ≫ inc (Γ Y) r (τ d) := by
  subst r
  refine ⟨(S.app _).hom ≫ (Γ Y).map (eqToHom (τ.sub d p.val)), ?_⟩
  rw [inc, inc, S.naturality, Category.assoc, ← Functor.map_comp]
  rfl

theorem echo_tint (S : Txn F τ X Y) (d : T) (e : Tint X p q) (m : Tint Y r s)
    (ep : τ.cut p = r) (eq : τ.cut q = s) :
    F.map ((sections _ _).map (e.proj.app d)) ≫ (S.app d).hom =
      (S.app d).hom ≫ (sections _ _).map (m.proj.app (τ d)) :=
  (((e.splits d).map (sections I C)).map F).commute ((m.splits _).map (sections J D))
    (move S d ep) (move S d eq)
end BSD.P4.Leg

/-! ## Projection and invertibility -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat Leg P2 QSlot LegTwist

variable {C : Context} {W V : WX C}

namespace BatchSlot

open Log

variable (P : BatchSlot W) {g : Glass C.R} {d : W.T} {U : W.vpG g}
variable (r : RepAt (P.body g) d U)

def proj (m : P.Mask) : U ⟶ U :=
  r.send r ((sections _ _).map (((P.paint g).proj m).app d))

def txn (s : W.Step V) (g : Glass C.R) :
    Txn (s.obsG g) s.tm (P.body g) ((P.step s).body g) :=
  s.slotTxnG (P.blank g) ((P.step s).blank g) (P.swap s)

def stepRep (s : W.Step V) :
    RepAt ((P.step s).body g) (s.tm d) ((s.pullG g).obj U) :=
  r.viaTxn (P.txn s g)

/-- Projectors respected across window steps. -/
lemma stepRep_proj (s : W.Step V) (m : P.Mask) :
    (P.step s).proj (P.stepRep r s) (P.pull s m) = (s.pullG g).map (P.proj r m) := by
  exact (P.txn s g).viaTxn_send _ _ _ <|
    echo_tint _ _ ((P.paint g).tint m) (((P.step s).paint g).tint _) (P.cut s m) (P.cut s mᶜ)

/-- Locality at an index via the associated spot step. -/
lemma batchLocal : BatchLocal U P.β (P.proj r) where
  top := by
    rw [proj, Painted.proj_top]
    change r.send r ((sections _ _).map (𝟙 _)) = _
    erw [CategoryTheory.Functor.map_id, RepBy.send_id]
  sum m h s := by
    unfold proj
    rw [Painted.proj_sum _ _ h]
    erw [NatTrans.app_sum, Functor.map_sum, RepBy.send_sum]
  locality i m n h := by
    let s := W.spotStep i
    have hm : P.pull s m = P.pull s n := funext fun _ => h
    have eq : (s.pullG g).map (P.proj r m) = (s.pullG g).map (P.proj r n) := by
      rw [← P.stepRep_proj, ← P.stepRep_proj, hm]
    exact congrArg (fun f => f.raw ()) eq

variable {d' : W.T} {U' : W.vpG g} (r' : RepAt (P.body g) d' U')

def rise (h : d ≤ d') : U ⟶ U' :=
  r.send r' ((Γ (P.body g)).map (homOfLE h))

lemma stepRep_rise (s : W.Step V) (h : d ≤ d') :
    (P.step s).rise (P.stepRep r s) (P.stepRep r' s) (s.tm.monotone h) =
      (s.pullG g).map (P.rise r r' h) :=
  (P.txn s g).viaTxn_send _ _ _ ((P.txn s g).naturality h)

lemma resolve (m : P.Mask) (h : d ≤ d') (gap : d = d' - P.leg.val)
    (hp : W.Unpinned g P.a.leg (P.pole m)) :
    Resolvent (P.rise r r' h) (P.proj r m) (P.proj r' m) := by
  have R := Resolvent.slot ((P.paint g).tint m) (P.take_mono le_top)
    (homOfLE h) gap (hp.leg P.hw P.i)
  obtain ⟨k, a, b⟩ := R.post (sections _ _)
  refine ⟨r'.send r k, ?_, ?_⟩
  · rw [rise, ← RepBy.send_comp]
    exact congrArg (r.send r) a
  · rw [rise, ← RepBy.send_comp]
    exact congrArg (r'.send r') b

/-- Total window. -/
abbrev batchWX : WX C :=
  W.pull (Sigma.fst : (Σ i, P.β i) → W.α) (W.b.comp Sigma.fst)

abbrev batchStep : W.Step P.batchWX :=
  W.pullStep Sigma.fst _ .rfl

abbrev total : BatchSlot P.batchWX := P.step P.batchStep

def dot : P.total.Mask := fun i => {i.2}

lemma fits : W.b.Batch P.β := by
  apply Budget.scaledModerate_of_expLin
  change Bound.ExpLin W.b.u (fun i => Fintype.card (Fin (P.batch.n i)))
  simpa using P.batch.exp_n

def dotProj : (VP.fan P.β).obj U ⟶ (VP.fan P.β).obj U :=
  P.total.proj (P.stepRep r P.batchStep) P.dot

lemma sum_proj : (VP.adj P.fits).sum (P.dotProj r) = 𝟙 U := by
  unfold dotProj
  exact BatchLocal.sum_proj (P.batchLocal r) (P.total.batchLocal (P.stepRep r P.batchStep))
    (P.stepRep_proj r P.batchStep) _

/-- Unpinning at the one-prime problem on the total window. -/
def Paid (g : Glass C.R) : Prop :=
  P.batchWX.Unpinned g P.total.a.leg (P.total.pole P.dot)

lemma iso (h : d ≤ d') (gap : d = d' - P.leg.val) (paid : P.Paid g) :
    IsIso (P.rise r r' h) := by
  refine BatchLocal.iso _ _ (P.sum_proj r) (P.sum_proj r') ?_
  change Resolvent ((P.batchStep.pullG g).map (P.rise r r' h))
    (P.total.proj (P.stepRep r P.batchStep) P.dot) (P.total.proj (P.stepRep r' P.batchStep) P.dot)
  rw [← P.stepRep_rise]
  refine P.total.resolve _ _ _ _ ?_ paid
  rw [gap, P.batchStep.tm.sub, ← P.step_leg]
  rfl

end BatchSlot
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
