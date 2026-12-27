module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Prefix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Savings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TailBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut


namespace BSD.P4.Snake

variable {ι : Type*} [LinearOrder ι] {J : Finset ι}

/-- A vertex occurring at this level. -/
structure Dot (J : Finset ι) (m b : ℤ) where
  i : ι
  mem : i ∈ J
  eqn : (idx J i : ℤ) = m - b

/-- Prefix at level b. -/
def rib (J : Finset ι) (m b : ℤ) := prefn J (m + 1 - b).toNat

lemma rib_sub {m b : ℤ} : rib J m b ⊆ J := prefn_subset ..

lemma rib_anti {m b c : ℤ} (h : b ≤ c) : rib J m c ⊆ rib J m b := prefn_mono _ (by omega)

lemma rib_high {m b : ℤ} (h : m < b) : rib J m b = ∅ := by
  rw [rib, show (m+1-b).toNat = 0 by omega, prefn_zero]

lemma rib_low {m b : ℤ} (h : b ≤ m + 1 - J.card) : rib J m b = J :=
  prefn_full (by omega)

namespace Dot

variable {m b : ℤ} (q : Dot J m b)

lemma inner : rib J m (b+1) = before J q.i := by
  rw [rib, show (m+1-(b+1)).toNat = idx J q.i by have := q.eqn; omega,
    prefn_idx]

lemma snoc : Snoc (rib J m (b+1)) (rib J m b) q.i := by
  rw [q.inner]
  refine ⟨?_, fun h => (mem_before.mp h).2⟩
  rw [rib, show (m+1-b).toNat = idx J q.i + 1 by have := q.eqn; omega,
    prefn_idx_succ q.mem]

lemma off (h : ¬ Nonempty (Dot J m b)) : rib J m (b+1) = rib J m b := by
  apply Finset.Subset.antisymm (rib_anti (by omega))
  intro i hi
  obtain ⟨hi,hb⟩ := mem_prefn.mp hi
  refine mem_prefn.mpr ⟨hi,?_⟩
  by_contra hn
  exact h ⟨⟨i,hi,by omega⟩⟩

instance : Subsingleton (Dot J m b) where
  allEq
    | ⟨i,h,e⟩, ⟨j,h',e'⟩ => by
      obtain rfl := (idx_eq_iff h h').mp (by omega)
      rfl

end Dot

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

namespace NegSys

variable (X : NegSys S C J) (m : ℤ) (R : List (Edge ι))

abbrev band (b : ℤ) := X.sub (rib_sub (m := m) (b := b))

namespace Yarn

abbrev coil (b) := (X.band m b).tuple

abbrev inc (b) : On [] (coil X m b) X.tuple :=
  X.res rib_sub

abbrev weak {b c} (h : b ≤ c) : On [] (coil X m c) (coil X m b) :=
  (X.band m b).res (rib_anti h)

lemma weak_inc {b c} (h : b ≤ c) :
    (weak X m h).ar R .nil ≫ (inc X m b).ar R .nil =
      (inc X m c).ar R .nil :=
  congrArg (fun f => On.ar f R .nil) (X.res_comp (rib_sub (m := m)) (rib_anti h))

private lemma zero_empty (he : J = ∅) : IsZero ((X.tuple.slot R).obj 0) := by
  subst he
  apply ((evaluation _ _).obj 0).map_isZero
    (.of_epi_eq_zero (X.tuple.π R) (X.isZero.eq_of_src ..))

private lemma iso_eq {L} (s : L ⊆ J) (h : L = J) :
    IsIso (((X.res s).ar R .nil).app 0) := by
  subst h
  rw [X.res_id]
  exact inferInstanceAs (IsIso (𝟙 _))

lemma low {b : ℤ} (h : b ≤ m + 1 - J.card) :
    IsIso (((inc X m b).ar R .nil).app 0) :=
  iso_eq X R rib_sub (rib_low h)

lemma high {b : ℤ} (h : m < b) : IsZero (((coil X m b).slot R).obj 0) :=
  zero_empty (X.band m b) R (rib_high h)

abbrev succ (b) := weak X m (show b ≤ b+1 by omega)

lemma off {b} (h : ¬ Nonempty (Dot J m b)) :
    IsIso (((succ X m b).ar R .nil).app 0) :=
  iso_eq _ R _ (Dot.off h)

variable {m} {b : ℤ} (q : Dot J m b)

abbrev tick := (S.div (rib J m (b+1)) q.i : T)

abbrev roll : On [] (coil X m b) ((X.v q.mem).twist (tick (S := S) q)) :=
  .ofHom ((X.band m b).step q.snoc).gr

lemma tick_eq : (0:T) + tick (S := S) q = S.prev J q.i := by
  rw [zero_add, tick, q.inner]; rfl

abbrev carriage : (((X.v q.mem).twist (tick (S := S) q)).slot R).obj 0 ≅
    ((X.v q.mem).slot R).obj (S.prev J q.i) :=
  ((X.v q.mem).slotTwist R _).app 0 ≪≫
    ((X.v q.mem).slot R).mapIso (eqToIso (tick_eq q))

abbrev spun : ((coil X m b).slot R).obj 0 ⟶ ((X.v q.mem).slot R).obj (S.prev J q.i) :=
  ((roll X q).ar R .nil).app 0 ≫ (carriage X R q).hom

lemma spun_ses (h : Forest R) :
    IsSES (((succ X m b).ar R .nil).app 0) (spun X R q) := by
  have := slotSES (succ X m b) (roll X q) (by
    rw [roll,On.ofHom_hom]; exact ((X.band m b).step q.snoc).ses) h
  exact (this.app 0).of_iso (Iso.refl _) (Iso.refl _) (carriage X R q)
    (by simp) (Category.id_comp _)

@[reassoc] lemma π_spun :
    ((coil X m b).π R).app 0 ≫ spun X R q =
      (((X.band m b).step q.snoc).gr.app 0 ≫
        (X.v q.mem).obj.map (eqToHom (tick_eq q))) ≫
      ((X.v q.mem).π R).app (S.prev J q.i) := by
  rw [spun, carriage, Iso.trans_hom, Iso.app_hom, ← Category.assoc, ← NatTrans.comp_app,
    On.π_ar, NatTrans.comp_app, Category.assoc, Category.assoc, roll, On.ofHom_hom]
  apply congrArg (_ ≫ ·)
  erw [← Category.assoc, ← NatTrans.comp_app, Bundle.π_slotTwist]
  exact ((X.v q.mem).π R).naturality _ |>.symm

lemma spun_nil :
    spun X [] q =
      ((X.band m b).step q.snoc).gr.app 0 ≫
        (X.v q.mem).obj.map (eqToHom (tick_eq q)) := by
  have := π_spun X [] q
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ at this
  rwa [Category.id_comp, Category.comp_id] at this

@[reassoc] lemma π_spun' :
    ((coil X m b).π R).app 0 ≫ spun X R q =
    spun X [] q ≫ ((X.v q.mem).π R).app (S.prev J q.i) := by
  rw [π_spun, spun_nil]

variable (m)
lemma mono (b : ℤ) (h : Forest R) : Mono (((succ X m b).ar R .nil).app 0) := by
  by_cases e : Nonempty (Dot J m b)
  · obtain ⟨q⟩ := e; exact (spun_ses X R q h).mono
  have := off X m R e
  infer_instance

lemma mono' (b : ℤ) (h : Forest R) : Mono (((inc X m b).ar R .nil).app 0) := by
  by_cases hb : b ≤ m + 1 - J.card
  · have := low X m R hb
    infer_instance
  replace hb := le_of_not_ge hb
  induction b, hb using Int.leInduction with
  | base => have := low X m R le_rfl; infer_instance
  | succ b _ ih =>
    have := mono X m R b h
    rw [← weak_inc X m R (show b ≤ b+1 by omega), NatTrans.comp_app]
    infer_instance
end Yarn

variable {R} (h : Forest R)

open Yarn

abbrev tape : Tail ((X.tuple.slot R).obj 0) where
  F b := ((coil X m b).slot R).obj 0
  inc b := ((inc X m b).ar R .nil).app 0
  weak k := ((weak X m k).ar R .nil).app 0
  weak_inc k := by rw [← NatTrans.comp_app, weak_inc]
  G b := cokernel (((succ X m b).ar R .nil).app 0)
  proj _ := cokernel.π _
  ses b := by have := mono X m R b h; exact .cokernel _
  R b := cokernel (((inc X m b).ar R .nil).app 0)
  π _ := cokernel.π _
  row b := by have := mono' X m R b h; exact .cokernel _

abbrev tape0 : Tail (X.tuple.obj.obj 0) := X.tape m (show Forest [] by simp)

lemma tape_finite : (X.tape m h).Finite :=
  ⟨⟨_, fun _ hb => low X m R hb⟩,
    ⟨m+1, fun _ hb => high X m R (by omega)⟩⟩

variable {m} {b : ℤ}

def spindle (q : Dot J m b) :
    (X.tape m h).G b ≅ ((X.v q.mem).slot R).obj (S.prev J q.i) where
  hom := ((X.tape m h).ses b).desc _ (spun_ses X R q h).zero
  inv := (spun_ses X R q h).desc _ ((X.tape m h).ses b).zero
  hom_inv_id := by
    rw [← cancel_epi ((X.tape m h).proj b), IsSES.g_desc_assoc, IsSES.g_desc,
      Category.comp_id]
  inv_hom_id := by
    have := (spun_ses X R q h).epi
    rw [← cancel_epi (spun X R q), IsSES.g_desc_assoc, IsSES.g_desc,
      Category.comp_id]

@[reassoc]
lemma proj_spindle (q : Dot J m b) :
    (X.tape m h).proj b ≫ (X.spindle h q).hom = spun X R q :=
  ((X.tape m h).ses b).g_desc _ _

abbrev spindle0 (q : Dot J m b) :
    (X.tape0 m).G b ≅ (X.v q.mem).obj.obj (S.prev J q.i) :=
  X.spindle (show Forest [] by simp) q

@[reassoc] lemma proj_spindle0 (q : Dot J m b) :
    (X.tape0 m).proj b ≫ (X.spindle0 q).hom = spun X [] q :=
  X.proj_spindle _ q

lemma tape_off (off : ¬ Nonempty (Dot J m b)) : IsZero ((X.tape m h).G b) :=
  ((X.tape m h).ses b).isIso_f_iff.mp (Yarn.off X m R off)

namespace Hom

variable {X} {Y : NegSys S C J} (f : X.Hom [] Y)

def weave (m : ℤ) :
    (X.tape0 m).Map (Y.tape0 m) ((f.map .nil).hom.app 0) where
  level b := ((f.sub rib_sub).map .nil).hom.app 0
  level_inc b := by
    change _ ≫ (Y.res rib_sub).hom.app 0 = (X.res rib_sub).hom.app 0 ≫ _
    exact (NatTrans.congr_app (f.map_res_hom _) 0).symm

@[reassoc]
lemma gr_spindle0 (q : Dot J m b) :
    (f.weave m).gr b ≫ (Y.spindle0 q).hom =
      (X.spindle0 q).hom ≫ (f.v q.mem).hom.app (S.prev J q.i) := by
  rw [← cancel_epi ((X.tape0 m).proj b), Tail.Map.proj_gr_assoc,
    proj_spindle0, ← Category.assoc ((X.tape0 m).proj b), proj_spindle0]
  erw [spun_nil, spun_nil, ← Category.assoc]
  have e := NatTrans.congr_app ((f.sub rib_sub).gr q.snoc) 0
  rw [NatTrans.comp_app, NatTrans.comp_app] at e
  change ((f.sub rib_sub).map _).hom.app 0 ≫ _ = _ at e
  unfold weave
  erw [e, Category.assoc, Category.assoc]
  apply congrArg (_ ≫ ·)
  exact ((f.v q.mem).hom.naturality _).symm

@[reassoc]
lemma spindle0_gr (q : Dot J m b) :
    (X.spindle0 q).inv ≫ (f.weave m).gr b =
      (f.v q.mem).hom.app (S.prev J q.i) ≫ (Y.spindle0 q).inv := by
  rw [← cancel_mono (Y.spindle0 q).hom, Category.assoc, gr_spindle0,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Hom

variable {X} {Y Z : NegSys S C J} {f : X.Hom [] Y} {g : Y.Hom [] Z}

lemma TermSES.thread (s : TermSES f g) (q : Dot J m b) :
    IsSES ((f.weave m).gr b) ((g.weave m).gr b) :=
  ((s q.mem).app _).of_iso
    (X.spindle0 q).symm (Y.spindle0 q).symm (Z.spindle0 q).symm
    (f.spindle0_gr _) (g.spindle0_gr _)

variable (X)

lemma tape_low (lo : b ≤ m + 1 - J.card) : IsIso ((X.tape m h).inc b) :=
  low X m R lo

lemma tape_high (hi : m < b) : IsZero ((X.tape m h).F b) :=
  high X m R hi

lemma tape0_off (off : ¬ Nonempty (Dot J m b)) : IsZero ((X.tape0 m).G b) :=
  X.tape_off _ off

end NegSys

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
