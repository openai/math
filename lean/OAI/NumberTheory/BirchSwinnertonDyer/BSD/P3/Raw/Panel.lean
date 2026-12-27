module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Node
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map

/-!
# Realized panels of a wide system

The raw sections use the same scalar wide systems as in P4.
Here we provide a unified API for their actual realized objects
(meromorphic, local, discs and principal parts), to which we will
apply arguments such as cube concentration in parallel.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits
open Common P4

inductive Panel
  | mero (S : Finset Nat.Primes)
  | laur (v : Place ℚ)
  | jet (v : Place ℚ) (d : ℝ)
  | prin (S : Finset Nat.Primes)

abbrev Node.panel : Node → Panel
  | .glob S => .mero S
  | .laur v => .laur v
  | .disc p => .jet (.finite (ratPlace p)) 0

open Wide

instance : Nonempty (Place ℚ) := ⟨.infinite ratInf⟩

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : Wide (Place ℚ) C} {f : X ⟶ Y}

namespace Panel

@[expose] def Wants : Panel → Place ℚ → ℝ → Prop
  | .mero S | .prin S => fun v d => v ∉ Splaces ℚ S ∧ d = 0
  | .laur _ => fun _ _ => False
  | .jet v d => fun v' d' => v' = v ∧ d' = d

@[expose] def Ready (p : Panel) (f : X ⟶ Y) : Prop :=
  ∀ v d, p.Wants v d → (f.localMap v).Allows d d

lemma ready (p : Panel) (h : f.Fits 1) : p.Ready f :=
  fun v d _ => (h v).allows (by simp)

lemma Ready.id (p : Panel) (X : Wide (Place ℚ) C) : p.Ready (𝟙 X) :=
  p.ready (.id X)

lemma Ready.zero (p : Panel) (X Y : Wide (Place ℚ) C) : p.Ready (0 : X ⟶ Y) :=
  p.ready (.zero X Y _)

variable {p : Panel}

lemma Ready.comp {g : Y ⟶ Z} (h : p.Ready f) (k : p.Ready g) : p.Ready (f ≫ g) :=
  fun v d t => (h v d t).comp (k v d t)

lemma Ready.add {g : X ⟶ Y} (h : p.Ready f) (k : p.Ready g) : p.Ready (f + g) :=
  fun v d t => (h v d t).add (k v d t)

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [SharedCat.SubobjectComplete C]

abbrev obj (p : Panel) (X : Wide (Place ℚ) C) : C :=
  match p with
  | .mero S => X.M (Splaces ℚ S)
  | .laur v => (X.band v).L
  | .jet v d => (X.band v).J d
  | .prin S => X.Y (Splaces ℚ S)

variable [AB5OfSize.{0,0} C]

@[expose] def map (p : Panel) (f : X ⟶ Y) : p.Ready f → (p.obj X ⟶ p.obj Y) :=
  match p with
  | .mero S => fun h => f.mapM (S := Splaces ℚ S) (fun v hv => h v 0 ⟨hv,rfl⟩)
  | .laur v => fun _ => (f.localMap v).mapL
  | .jet v d => fun h => (f.localMap v).mapJ (h v d ⟨rfl,rfl⟩)
  | .prin S => fun h => f.mapY (S := Splaces ℚ S) (fun v hv => h v 0 ⟨hv,rfl⟩)

@[simp] lemma map_id (p : Panel) (X : Wide (Place ℚ) C) :
    p.map (𝟙 X) (.id _ _) = 𝟙 _ := by
  cases p <;> simp [map,obj]

@[simp] lemma map_zero (p : Panel) (X Y : Wide (Place ℚ) C) :
    p.map (0 : X ⟶ Y) (.zero _ _ _) = 0 := by
  cases p <;> simp [map,obj]

@[reassoc] lemma map_map {g : Y ⟶ Z} (h : p.Ready f) (k : p.Ready g) :
    p.map f h ≫ p.map g k = p.map (f ≫ g) (h.comp k) := by
  cases p <;> simp [map,obj,Hom.mapM_mapM, Band.Hom.mapJ_mapJ, Hom.mapY_mapY]

lemma map_add {g : X ⟶ Y} (h : p.Ready f) (k : p.Ready g) :
    p.map (f + g) (h.add k) = p.map f h + p.map g k := by
  cases p <;> simp [map,obj]
  · exact Hom.mapM_add _ _
  · exact Band.Hom.mapJ_add _ _
  · exact Hom.mapY_add _ _

@[reassoc] lemma congr_map {g : X ⟶ Y} (e : f = g) (h : p.Ready f) :
    p.map f h = p.map g (e ▸ h) := by subst g; rfl

end Panel

namespace Node
variable {n n' n'' : Node}

lemma ready (h : f.Integral ∅) : n.panel.Ready f := by
  intro v d w
  cases n with
  | laur => exact w.elim
  | _ => exact w.2.symm ▸ h v (by simp)

lemma ready_mono (e : n ≤ n') (h : n.panel.Ready f) : n'.panel.Ready f := by
  intro v d w
  apply h
  cases e with
  | enlarge e => exact ⟨fun hv => w.1 (Splaces_mono e hv), w.2⟩
  | toDisc e =>
    obtain ⟨rfl, rfl⟩ := w
    exact ⟨by simpa, rfl⟩
  | toLaur | incl => exact w.elim
  | _ => exact w

variable [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [SharedCat.SubobjectComplete C] [AB5OfSize.{0,0} C]

variable (X)

def jump (e : n ≤ n') : n.panel.obj X ⟶ n'.panel.obj X := by
  cases n <;> cases n'
  · exact X.enlarge (Splaces_mono (by cases e; assumption))
  · exact X.loc _ _
  · exact X.locJet (by cases e; simpa)
  · exact False.elim (by cases e)
  · exact eqToHom (by cases e; rfl)
  · exact False.elim (by cases e)
  · exact False.elim (by cases e)
  · rename_i p v
    have hv : v = .finite (ratPlace p) := by cases e; rfl
    subst v
    exact (X.band _).jetι 0
  · exact eqToHom (by cases e; rfl)


variable {S T : Finset Nat.Primes} {p : Nat.Primes}

lemma jump_glob (e : glob S ≤ glob T) :
    jump X e = X.enlarge (Splaces_mono (by cases e; assumption)) := by rfl

lemma jump_laur {v} (e : glob S ≤ laur v) :
    jump X e = X.loc (Splaces ℚ S) v := by rfl

lemma jump_disc (e : glob S ≤ disc p) :
    jump X e = X.locJet (by cases e; simpa) := by rfl

lemma jump_incl (p) : jump X (incl p) = (X.band _).jetι 0 := by rfl

@[simp] lemma jump_refl (n) : jump X (le_refl n) = 𝟙 _ := by
  cases n
  · rename_i S
    rw [jump_glob, ← cancel_mono (X.loc (Splaces ℚ S) (.infinite ratInf))]
    simp
  · rfl
  · rfl

instance (e : n ≤ n') : Mono (jump X e) := by
  cases e with
  | enlarge => rw [jump_glob]; infer_instance
  | toLaur => rw [jump_laur]; infer_instance
  | toDisc => rw [jump_disc]; infer_instance
  | incl => rw [jump_incl]; infer_instance
  | _ => rw [jump_refl]; infer_instance

@[reassoc (attr := simp)] lemma jump_jump (e : n ≤ n') (g : n' ≤ n'') :
    jump X e ≫ jump X g = jump X (e.trans g) := by
  cases e with
  | enlarge =>
    cases g with
    | enlarge =>
      rw [jump_glob, jump_glob, jump_glob,
        ← cancel_mono (X.loc _ (.infinite ratInf))]
      simp
    | toLaur => rw [jump_glob, jump_laur, jump_laur, enlarge_loc]
    | toDisc =>
      rw [jump_glob, jump_disc, jump_disc, ← cancel_mono ((X.band _).jetι 0)]
      simp
  | toDisc =>
    cases g with
    | incl => rw [jump_disc, jump_incl, jump_laur, locJet_ι]
    | disc => simp
  | toLaur | incl => cases g; simp
  | laur | disc => simp

variable {X}

@[reassoc] lemma map_jump (e : n ≤ n') (h : n.panel.Ready f) :
    n.panel.map f h ≫ jump Y e = jump X e ≫ n'.panel.map f (ready_mono e h) := by
  cases e with
  | enlarge => exact Hom.mapM_enlarge f _ _
  | toLaur => exact Hom.mapM_loc f _ _
  | toDisc => exact Hom.mapM_locJet f _ _
  | incl => exact (Band.Hom.jetι_mapL _ _).symm
  | _ => rw [jump_refl, jump_refl, Category.id_comp, Category.comp_id]

end Node

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
