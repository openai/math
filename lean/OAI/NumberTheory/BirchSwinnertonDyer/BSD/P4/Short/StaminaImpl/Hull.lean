module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Cage.Cage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Bearings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightWeight
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl
open _root_.CategoryTheory CategoryTheory Filter
open P2 P3 SharedCat LegTwist

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable (S : Sense R p I) (w : Wrd I) (L : Link I)

local notation "ι" => singleRail (I := I) p

def mark (p : Nat.Primes) (q : Cut Pole) : Cut (RefinedPole p) :=
  ⟨_, map_nonneg (ordinary _) q.2⟩

lemma cut_pin (i : I) (q : Cut Pole) :
    (ι).cut (unaryCut i q) = pinCut i (mark p q) :=
  Subtype.ext (STw.ofTT_unary ..)

private abbrev edges (i j : I) : Cut (STw p I) → Prop :=
  LegTwist.Edge (fun s => s.val.Capped) i j

private lemma arrow (i j : I) (s : Cut Seam) (h : s.val.Capped) :
    edges i j ((ι).cut (seamCut i j s)) := by
  rw [show (ι).cut (seamCut i j s) = edgeCut i j s from Subtype.ext (STw.ofTT_pair ..)]
  exact .seam s h

private lemma forward : edges L.x L.y ((ι).cut L.cut) :=
  arrow _ _ _ (.of_edge L.compact)

private lemma backward : edges L.y L.x ((ι).cut L.cut) := by
  rw [Link.cut, ← seamCut_rev]
  exact arrow _ _ _ (.of_edge L.compact.transpose)

private def Avoid (ps : List (Cut (STw p I))) (i : I) : Prop :=
  ∃ vs, P2.Rooted (Mark true) edges ps vs ∧ i ∉ vs

private lemma avoid_one {i j : I} (hne : i ≠ j) {q : Cut (STw p I)}
    (h : edges i j q) : Avoid [q] j := by
  classical
  refine ⟨[i],⟨fun k => if k = i then 1 else 0,
    .cons (.edge j ?_ h) (by simp) .nil⟩, by simp [hne.symm]⟩
  simp [hne.symm]

private lemma avoid_link (i : I) (hi : i ∈ L.ends) : Avoid [(ι).cut L.cut] i := by
  simp only [Link.ends, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl
  · exact avoid_one L.ne.symm (backward L)
  · exact avoid_one L.ne (forward L)

lemma seam_rail (D : OrdTw I) : (ι D).twist.seam = D.seam := rfl
lemma leg_rail (D : OrdTw I) : (ι D).leg = 0 := rfl

lemma width_rail (D : OrdTw I) : (ι D).twist.width = D.width := by
  funext i
  change mass (ordinary (RefinedPole p) (D.pole i)) + D.seam.offset i = _
  rw [RefinesPole.mass_ordinary]; rfl

lemma mark_mass (q : Cut Pole) : mass (mark p q).val = mass q.val :=
  RefinesPole.mass_ordinary ..

variable [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
private def Detected {C T : Type*} [Category* C] [Abelian C] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] (F : Sh I T C) (q : Cut T) (d : T) : Prop :=
  Mono ((Γmap (QSlot.π F [q])).app d)

private lemma from_low {C : Type*} [Category* C] [Abelian C] {X : Sh I (STw p I) C}
    {i ps vs d b q}
    (low : LowerBand LegTwist.rectangle (RΓ X) ps vs d Set.univ b)
    (t : Toll LegTwist.rectangle Set.univ b i q)
    (nd : (i :: vs).Nodup) (reg : QSlot.Regular X (q :: ps)) :
    Detected (QSlot X ps) q d :=
  low.detect_π t nd reg

private lemma tester (i : I) (hi : i ∈ L.ends) :
    (∀ q, QSlot.Reg (L.slot ι (S.X w)) ((ι).cut (unaryCut i q))) ∧
    ∀ d, ∀ᶠ q in large, Detected (L.slot ι (S.X w)) ((ι).cut (unaryCut i q)) d := by
  obtain ⟨vs,r,hi⟩ := avoid_link (p := p) L i hi
  have nd : (i :: vs).Nodup := .cons hi r.nodup
  have reg q : QSlot.Regular (S.X w) [pinCut i q, (ι).cut L.cut] :=
    (S.isPMat w).toIsSheaf.regular ((S.flex w).clean
      (r.prepend (.cons (.pin _) .nil) nd).forest)
  constructor
  · intro q
    rw [cut_pin]
    exact (reg _).head
  · intro d
    obtain ⟨b,low⟩ := (S.flex w).eventual.lowerBand (S.flex w).allows r d
    have h : ∀ᶠ q : Cut Pole in large, b i ≤ mass q.val :=
      (eventually_ge_atTop _).comap _
    filter_upwards [h] with q hq
    rw [cut_pin]
    exact from_low low ⟨Set.mem_univ i, mark p q, rfl, by rwa [mark_mass]⟩ nd (reg _)

omit [LinearOrder I] in
private lemma detect {C T : Type*} [Category* C] [Abelian C] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {F G : Sh I T C} {e d : T} {f : Sat F G e} {q : Cut T}
    (h : (f.qslot [q]).IsInvertible) (hm : Detected F q d) :
    Mono ((Γmap f.asNat).app d) := by
  change Mono ((sections I _).map ((QSlot.π F [q]).app d)) at hm
  change Mono ((sections I _).map (f.app d _ le_rfl))
  have := h.app₀ d
  refine @mono_of_mono _ _ _ _ _ _ ((sections I _).map ((QSlot.π G [q]).app _)) ?_
  rw [← Functor.map_comp,← f.π_qslot,Functor.map_comp]
  infer_instance

variable {S L} {x y : Wrd I} {e D : OrdTw I}
  {f : Sat (L.slot (singleRail p) (S.X x)) (L.slot (singleRail p) (S.X y)) ((singleRail p).lin e)}

lemma mono (hx : ReadsIso ι f L.x) : Mono f.asNat := by
  refine ((S.isPMat x).toIsSheaf.qslot _).mono_of_high
    (((S.isPMat y).toIsSheaf.qslot _).translate _) (.of_forall fun d => ?_)
  unfold ReadsIso at hx
  obtain ⟨q,hq,hm⟩ := (hx.and_eventually
    ((tester S x L L.x (Or.inl rfl)).2 d)).exists
  exact detect hq hm

variable {Z : Sh I (STw p I) (Obj S.P)}
  {g : Sat.translate ((singleRail p).lin e) ⋙ L.slot (singleRail p) (S.X y) ⟶ Z}

private lemma free (s : IsSES f.asNat g) {i : I} (hi : i ∈ L.ends)
    (h : ReadsIso ι f i) :
    ∃ᶠ q in large, ∀ {a b : OrdTw I}, a + (unaryCut i q).val = b →
      Nonempty (Z.obj (ι a) ≅ Z.obj (ι b)) := by
  unfold ReadsIso at h
  refine h.mono fun q hq a b hab => ?_
  have hd : ι a + ((ι).cut (unaryCut i q)).val = ι b := by
    rw [← hab,(ι).add]
    rfl
  exact ⟨@asIso _ _ _ _ _ (probe s ((tester S x L i hi).1 q) ((tester S y L i hi).1 q) hq hd)⟩

private lemma freeing (s : IsSES f.asNat g)
    (hx : ReadsIso ι f L.x) (hy : ReadsIso ι f L.y) :
    ∃ᶠ q in large ×ˢ large, ∀ {a b : OrdTw I}, a + duo L q = b →
      Nonempty (Z.obj (ι a) ≅ Z.obj (ι b)) := by
  refine (frequently_prod_and.mpr
    ⟨free s (Or.inl rfl) hx,free s (Or.inr rfl) hy⟩).mono ?_
  rintro q ⟨h,k⟩ a _ rfl
  exact (h (a := a) rfl).map2 (· ≪≫ ·) (k (add_assoc ..))

variable {s : Set I}

omit [Fintype I] [LinearOrder I] in
lemma safe_nn (x : Wrd I) : 0 ≤ safe x := fun i => x.margin_nonneg i Letter.poleHeight_nonneg

variable (S) in
lemma Trim.pure (h : Trim ∅ s (safe x) D) :
    Cage.Pure ((RΓ (S.X x)).obj (ι D)) s.ncard := by
  constructor
  · apply (S.flex x).lower
    rw [Twist.BigOn,Twist.width_neg,width_rail,Twist.seam_neg,seam_rail,leg_rail,WW.bias_zero]
    rw [← Twist.width_neg]
    refine h.lower.mono ?_
    exact fun i _ => x.margin_mono i (fun a _ _ => a.hi_le_poleHeight)
  · rw [show (s.ncard : ℤ) = Nat.card I - (sᶜ.ncard : ℤ) by
      rw [← s.ncard_add_ncard_compl]
      simp]
    apply (S.flex x).upper
    rw [Twist.BigOn,width_rail,seam_rail,leg_rail,Pi.neg_apply, WW.bias_zero]
    refine h.upper.mono fun i _ => ?_
    rw [Pi.neg_apply, ← WW.margin_neg]
    exact x.margin_mono i (fun a _ _ => neg_le.mpr a.neg_poleHeight_le_lo)

section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

/-- Bounds tested at the negative and positive adjustments respectively. -/
private def Bracket (X Y : Chart I ⥤ C) (lo hi : ℤ) : Prop :=
  ((cech I).cochainFunctor.obj X).IsGE lo ∧ ((cech I).cochainFunctor.obj Y).IsLE hi
variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Chart I ⥤ C} {lo hi : ℤ}

private lemma Bracket.third {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    (sx : IsSES f g) (sy : IsSES f' g')
    (h₁ : Bracket X₁ Y₁ (lo + 1) hi) (h₂ : Bracket X₂ Y₂ (lo + 1) hi) :
    Bracket X₃ Y₃ lo hi := by
  obtain ⟨xl,yl⟩ := h₁
  obtain ⟨xm,ym⟩ := h₂
  exact ⟨(sx.map (cech I).cochainFunctor).les.isGE₃ _
            (CochainComplex.isGE_of_ge _ _ (lo + 1) (by omega)) xl,
         (sy.map (cech I).cochainFunctor).les.isLE₃ _ ym
            (CochainComplex.isLE_of_le _ hi _ (by omega))⟩

private lemma Bracket.identify (h : Bracket X₁ Y₁ lo lo) (x : X₁ ≅ X₂) (y : X₂ ≅ Y₁) :
    Cage.Pure ((cech I).cochainFunctor.obj X₂) lo := by
  obtain ⟨hl,hu⟩ := h
  exact ⟨CochainComplex.isGE_of_iso ((cech I).cochainFunctor.mapIso x) _,
         CochainComplex.isLE_of_iso ((cech I).cochainFunctor.mapIso y.symm) _⟩

end

variable (S)
private lemma move (h : Trim L.ends s (safe x) D) (hd : Disjoint s L.ends) :
    ∀ᶠ q in large ×ˢ large, Bracket
      ((S.X x).obj (ι (D - duo L q)))
      ((S.X x).obj (ι (D + duo L q)))
      (s.ncard + 1 + 1) s.ncard := by
  filter_upwards [h.moves hd] with q hq
  rw [show (s.ncard : ℤ) + 1 + 1 = (s ∪ L.ends).ncard by
    rw [Set.ncard_union_eq hd,Set.ncard_pair L.ne]
    omega]
  exact ⟨(hq.1.pure S).1,(hq.2.pure S).2⟩

private lemma move_slot (h : Trim L.ends s (safe x) D) (hd : Disjoint s L.ends) :
    ∀ᶠ q in large ×ˢ large, Bracket
      ((L.slot ι (S.X x)).obj (ι (D - duo L q)))
      ((L.slot ι (S.X x)).obj (ι (D + duo L q)))
      (s.ncard + 1) s.ncard := by
  filter_upwards [move S h hd,move S h.minus hd] with q hq hq'
  rw [sub_right_comm, sub_add_eq_add_sub, (ι).sub _ L.cut.val,(ι).sub _ L.cut.val] at hq'
  exact Bracket.third ((S.reg x ((ι).cut L.cut)).ses_app _)
    ((S.reg x _).ses_app _) hq' hq

variable {S}

/-- Cokernel on S-slots: both inertia bounds survive subtracting any
subset of the outside pins. The two adjustments, in opposite directions,
measure the very same cohomology. -/
theorem cokernel_pure (seq : IsSES f.asNat g)
    (hx : ReadsIso ι f L.x) (hy : ReadsIso ι f L.y)
    (h : Trim L.ends s (safe x) D) (k : Trim L.ends s (safe y) (D + e))
    (hd : Disjoint s L.ends) :
    Cage.Pure ((RΓ Z).obj (ι D)) s.ncard := by
  obtain ⟨q,iso,a,b⟩ := ((freeing seq hx hy).and_eventually
    ((move_slot S h hd).and (move_slot S k hd))).exists
  rw [add_sub_right_comm,add_right_comm D e,(ι).add _ e,(ι).add _ e] at b
  obtain ⟨i⟩ := iso (sub_add_cancel D (duo L q))
  obtain ⟨j⟩ := iso (a := D) rfl
  exact (a.third (seq.app _) (seq.app _) b).identify i j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.StaminaImpl
