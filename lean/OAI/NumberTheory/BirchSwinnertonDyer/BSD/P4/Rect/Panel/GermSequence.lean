module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel.Leaves
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPairLimit

/-!
# The sequence comparing two tails at one star

* `residue` (z) is in IP, tail product mod tail sum; also the
  direct limit of products as the initial point goes up.
* The corresponding germs are in PIP:
  * `Germ` (k), finite-support tail germ, from Leaves.
  * `HatGerm` (γ), product tail germ.
  * Here we realize both as inverse limits under the inclusions
    from deeper tails.
* Short exact sequence k → γ → z, by these inverse limits.

All this works for split slabs in a general abelian category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open BSD.SharedCat

attribute [local instance_reducible] IP.const PIP.const PIP.ofPro

variable {a b : ℝ}

section
variable {C : Type*} [Category* C] [Preadditive C] {P : Panel C}

@[instance_reducible]
def Roll.up (R : P.Roll) : ℝ ⥤ C where
  obj := R.obj
  map f := R.toss f.le
  map_id _ := R.jump_self _
  map_comp _ g := (R.jump_toss _ g.le).symm

@[instance_reducible]
def Roll.down (R : P.Roll) : ℝᵒᵖ ⥤ C where
  obj a := R.obj a.unop
  map _ := R.jump _ _
  map_id _ := R.jump_self _
  map_comp f _ := (R.jump_jump f.unop.le _).symm


namespace Roll
variable (R : P.Roll)

/-- The error in jumping twice factors through a finite slab. -/
lemma jump_jump_error (a b c) :
    R.jump a c =
    R.tip a b ≫ R.put c _ + R.jump a b ≫ R.jump b c := by
  rcases le_total a b with h|h
  · calc
      _ = 𝟙 _ ≫ R.jump a c := (id_comp _).symm
      _ = _ := by
        rw [← R.total h, Preadditive.add_comp, assoc, R.put_jump (I := ⟨a,b⟩) le_rfl, assoc, R.jump_jump h]
  · have w : IsZero (P.K ⟨a,b⟩) := P.empty h
    rw [w.eq_of_tgt (R.tip a b) 0, zero_comp, zero_add, R.jump_jump h]

variable {D : Type*} [Category* D] [Preadditive D]
  (F : C ⥤ D)

/-- Jump into a map killing all insertions. -/
@[instance_reducible]
def upCocone [F.Additive] {T} (u : F.obj (R.obj a) ⟶ T)
    (h : ∀ i, F.map (R.put a i) ≫ u = 0) :
    Cocone (R.up ⋙ F) :=
  Cocone.mk T {
    app := fun b => F.map (R.jump b a) ≫ u
    naturality := by
      intro b c _
      change F.map (R.jump b c) ≫ F.map (R.jump c a) ≫ u =
        (F.map (R.jump b a) ≫ u) ≫ 𝟙 _
      rw [comp_id, R.jump_jump_error b c a, F.map_add, Preadditive.add_comp,
        F.map_comp_assoc, h, comp_zero, zero_add, F.map_comp_assoc]
  }


/-- Jump out of a map killed by all readings. -/
@[instance_reducible]
def downCone [F.Additive] {T} (u : T ⟶ F.obj (R.obj a))
    (h : ∀ b, u ≫ F.map (R.tip a b) = 0) :
    Cone (R.down ⋙ F) :=
  Cone.mk T {
    app := fun b => u ≫ F.map (R.jump a b.unop)
    naturality := by
      rintro ⟨b⟩ ⟨c⟩ _
      change 𝟙 _ ≫ u ≫ F.map (R.jump a c) =
        (u ≫ F.map (R.jump a b)) ≫ F.map (R.jump b c)
      rw [id_comp, R.jump_jump_error a b c, F.map_add, Preadditive.comp_add,
        F.map_comp, ← assoc, h, zero_comp, zero_add, F.map_comp, assoc]
  }

omit [Preadditive D] in
lemma up_jump (c : Cocone (R.up ⋙ F)) (a b) :
    F.map (R.jump a b) ≫ c.ι.app b = c.ι.app a := by
  rcases le_total a b with h|h
  · exact c.w (homOfLE h)
  · have e : F.map (R.jump b a) ≫ c.ι.app a = c.ι.app b := c.w (homOfLE h)
    rw [← e, ← F.map_comp_assoc, R.jump_jump h, R.jump_self, F.map_id, id_comp]


omit [Preadditive D] in
lemma down_jump (c : Cone (R.down ⋙ F)) (a b) :
    c.π.app (op a) ≫ F.map (R.jump a b) = c.π.app (op b) := by
  rcases le_total b a with h|h
  · exact c.w (homOfLE h).op
  · have e : c.π.app (op b) ≫ F.map (R.jump b a) = c.π.app (op a) :=
      c.w (homOfLE h).op
    rw [← e, assoc, ← F.map_comp, R.jump_jump h, R.jump_self, F.map_id (R.obj b)]
    exact comp_id _

lemma down_get [F.Additive] (c : Cone (R.down ⋙ F)) {I : Slab} (h : a ≤ I.lo) :
    c.π.app (op a) ≫ F.map (R.get h) = 0 := by
  rw [← R.down_jump F c I.hi a, assoc, ← F.map_comp, R.jump_get_zero h le_rfl,
    F.map_zero, comp_zero]

lemma up_put [F.Additive] (c : Cocone (R.up ⋙ F)) (a) (I : Slab) :
    F.map (R.put a I) ≫ c.ι.app a = 0 := by
  rw [← R.up_jump F c a (max a I.hi), ← F.map_comp_assoc,
    R.put_toss _ (le_max_left ..), R.put_zero (le_max_right ..),
    F.map_zero, zero_comp]


omit [Preadditive D] in
lemma down_mono {c : Cone (R.down ⋙ F)} (hc : IsLimit c) (a) : Mono (c.π.app (op a)) :=
  ⟨fun _ _ e => hc.hom_ext fun ⟨b⟩ => by
    rw [← R.down_jump F c a b, ← assoc, ← assoc, e]⟩

omit [Preadditive D] in
lemma up_epi {c : Cocone (R.up ⋙ F)} (hc : IsColimit c) (a) : Epi (c.ι.app a) :=
  ⟨fun _ _ e => hc.hom_ext fun b => by
    rw [← R.up_jump F c b a, assoc, assoc, e]⟩

end Roll
end

universe v

variable {C : Type*} [Category.{v} C] [Abelian C] (P : Panel C)

/-! ## Tail product modulo tail sum -/

/-- The z term. -/
def residue : IP C := colimit (P.hat.up ⋙ Ind.yoneda)

def residueπ (a) : Ind.yoneda.obj (P.hat.obj a) ⟶ P.residue :=
  colimit.ι (P.hat.up ⋙ Ind.yoneda) a

instance (a) : Epi (P.residueπ a) :=
  P.hat.up_epi Ind.yoneda (colimit.isColimit _) a

@[reassoc]
lemma jump_residueπ (a b) :
    Ind.yoneda.map (P.hat.jump a b) ≫ P.residueπ b = P.residueπ a :=
  P.hat.up_jump Ind.yoneda (colimit.cocone _) a b

def residueCocone : Cocone (P.hat.up ⋙ Ind.yoneda) := colimit.cocone _

def residueColimit : IsColimit P.residueCocone := colimit.isColimit _


lemma residue_ses (a) : IsSES (P.toHat a) (P.residueπ a) := by
  have w : P.toHat a ≫ P.residueπ a = 0 := by
    apply (P.eColim a).hom_ext
    intro b
    change P.E.put a ⟨a,b⟩ ≫ _ = _ ≫ 0
    rw [comp_zero, P.put_toHat_assoc]
    exact P.hat.up_put Ind.yoneda P.residueCocone ..
  refine ⟨.of_isCokernel w (CokernelCofork.IsColimit.ofπ' _ _ ?_), inferInstance, inferInstance⟩
  intro T u wu
  let c := P.hat.upCocone Ind.yoneda u (fun i => by
    rw [← P.put_toHat_assoc, wu, comp_zero])
  refine ⟨P.residueColimit.desc c, (P.residueColimit.fac c a).trans ?_⟩
  change Ind.yoneda.map (P.hat.jump a a) ≫ u = _
  rw [P.hat.jump_self, Ind.yoneda.map_id, id_comp]

/-! ## k as an inverse limit -/

def germCone : Cone (P.E.down ⋙ Pro.const) :=
  Cone.mk P.Germ {
    app a := P.inc a.unop
    naturality _ _ _ := (id_comp _).trans (P.inc_jump ..).symm
  }

def germLimit : IsLimit P.germCone := by
  have w (c : Cone (P.E.down ⋙ Pro.const)) :
      c.π.app (op 0) ≫ P.reduce 0 = 0 :=
    (P.reduce_zero_iff _).mpr (fun h => P.E.down_get Pro.const c h)
  refine
    { lift := fun c => P.lift _ (w c)
      fac := ?_
      uniq := ?_ }
  · rintro c ⟨a⟩
    change P.lift _ (w c) ≫ P.inc a = _
    rw [← P.inc_jump 0 a, ← assoc, P.lift_inc]
    exact P.E.down_jump Pro.const c 0 a
  · intro c m h
    exact (cancel_mono (P.inc 0)).mp ((h _).trans (P.lift_inc _ (w c)).symm)


/-! ## Product germ -/

/-- The γ term. -/
def HatGerm : PIP C := limit (P.hat.down ⋙ PIP.ofPro)

def hatGermCone : Cone (P.hat.down ⋙ PIP.ofPro) := limit.cone _

def hatGermLimit : IsLimit P.hatGermCone := limit.isLimit _

def hatInc (a) : P.HatGerm ⟶ PIP.ofPro.obj (P.hat.obj a) :=
  P.hatGermCone.π.app (op a)

instance (a) : Mono (P.hatInc a) :=
  P.hat.down_mono _ P.hatGermLimit a

@[reassoc]
lemma hatInc_jump (a b) :
    P.hatInc a ≫ PIP.ofPro.map (P.hat.jump a b) = P.hatInc b :=
  P.hat.down_jump _ P.hatGermCone a b

@[reassoc]
lemma hatInc_get {I : Slab} (h : a ≤ I.lo) :
    P.hatInc a ≫ PIP.ofPro.map (P.hat.get h) = 0 :=
  P.hat.down_get _ P.hatGermCone h


lemma factors_hatInc {T} (u : T ⟶ PIP.ofPro.obj (P.hat.obj a))
    (h : ∀ b, u ≫ PIP.ofPro.map (P.hat.tip a b) = 0) :
    ∃ t, t ≫ P.hatInc a = u := by
  let c := P.hat.downCone PIP.ofPro u h
  refine ⟨P.hatGermLimit.lift c, (P.hatGermLimit.fac c (op a)).trans ?_⟩
  change u ≫ PIP.ofPro.map (P.hat.jump a a) = _
  rw [P.hat.jump_self, PIP.ofPro.map_id, comp_id]

/-! ## Comparison sequence -/

def germToHatDiagram :
    P.E.down ⋙ Pro.const ⟶ P.hat.down ⋙ PIP.ofPro where
  app a := Pro.const.map (P.toHat a.unop)
  naturality := by
    rintro ⟨a⟩ ⟨b⟩ _
    change Pro.const.map (P.E.jump a b) ≫ _ = Pro.const.map (P.toHat a) ≫
      Pro.const.map (Ind.yoneda.map (P.hat.jump a b))
    rw [← Pro.const.map_comp, ← Pro.const.map_comp, P.jump_toHat]


def germToHat : P.Germ ⟶ P.HatGerm :=
  P.hatGermLimit.map P.germCone P.germToHatDiagram

@[reassoc]
lemma germToHat_inc (a) :
    P.germToHat ≫ P.hatInc a = P.inc a ≫ Pro.const.map (P.toHat a) :=
  P.hatGermLimit.map_π P.germCone P.germToHatDiagram (op a)

def hatToResidueDiagram :
    P.hat.down ⋙ PIP.ofPro ⟶ (Functor.const _).obj (Pro.const.obj P.residue) where
  app a := Pro.const.map (P.residueπ a.unop)
  naturality := by
    rintro ⟨a⟩ ⟨b⟩ _
    change Pro.const.map (Ind.yoneda.map (P.hat.jump a b)) ≫ _ =
      Pro.const.map (P.residueπ a) ≫ 𝟙 _
    rw [← Pro.const.map_comp, P.jump_residueπ, comp_id]

def hatToResidue : P.HatGerm ⟶ Pro.const.obj P.residue :=
  P.hatInc 0 ≫ Pro.const.map (P.residueπ 0)

lemma hatToResidue_eq (a) :
    P.hatToResidue = P.hatInc a ≫ Pro.const.map (P.residueπ a) := by
  rw [hatToResidue, ← P.jump_residueπ 0 a, Pro.const.map_comp, ← assoc]
  exact congrArg (fun f => f ≫ _) (P.hatInc_jump 0 a)

attribute [local instance] IsCofiltered.isConnected
lemma germSequence : IsSES P.germToHat P.hatToResidue :=
  IsSES.of_isLimit P.germLimit P.hatGermLimit (isLimitConstCone _ _)
    P.germToHatDiagram P.hatToResidueDiagram
    (fun i => (P.residue_ses i.unop).map Pro.const)
    (fun i => P.germToHat_inc i.unop)
    (fun i => (comp_id _).trans (P.hatToResidue_eq i.unop))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel
