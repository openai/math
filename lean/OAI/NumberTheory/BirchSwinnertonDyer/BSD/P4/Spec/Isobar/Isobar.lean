module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History.Chronicle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Enter

/-!
# Entering a deck laid over the reference chart

Portal at a sheet known to equal a chart sheet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite

namespace BSD.P4.Spec.Isobar

open P3.Raw Common Wide BSDSpec.Laurent P3.Spec History

abbrev Fab (M : FAb) : FiniteAb := ⟨M.obj,M.property⟩
abbrev frost (A : Primary) (p n) := Fab (A.obj.floe p n)

variable {C : Context} {I : Finset ℝ} {S : Finset Nat.Primes}
    {live : (I : Set ℝ) ⊆ C.model.axes} {d : Page I} {D : Sheet C}
    (e : sheet C live d = D)
    (A : Primary) (c : ℝ) (a : BSDSpec.Laurent.Shape I) (v : (world S).V) (p : Nat.Primes) (n : ℕ)

abbrev basin :=
  (D.deck (spokes a) A c p n).band v.val

abbrev lake :=
  ((D.deck (spokes a) A c p n).band v.val).L

def wet :
    (chronicle S live).L v d a (frost A p n) ⟶ lake (D := D) A c a v p n :=
  eqToHom (congrArg (fun D => ((D.wide (spokes a) (A.obj.floe p n)).band v.val).L) e) ≫
  D.enter (wheel C live (m := .laur v) ⟨a,trivial⟩) A c p n

lemma wet_refl : wet (D := sheet C live d) rfl A c a v p n =
    (sheet C live d).enter (wheel C live (m := .laur v) ⟨a,trivial⟩) A c p n :=
  Category.id_comp _

lemma wet_portal : wet (D := sheet C live d) rfl A c a v p n =
    (((sheet C live d).portal (spokes a) A c p n).localMap v.val).mapL :=
  wet_refl ..

instance : IsIso (wet e A c a v p n) := by
  subst D
  rw [wet_refl]
  exact Sheet.isIso_enter _ _ _ _ _ _ (.laur _ _)

@[reassoc]
lemma thaw {n m} (u : op n ⟶ op m) :
    wet e A c a v p n ≫ ((D.deckMelt (spokes a) A c p u).localMap v.val).mapL =
    (chronicle S live).map (.laur v) d a (frost A p n) (frost A p m) (A.obj.thaw p u).hom ≫
      wet e A c a v p m := by
  subst D
  rw [wet_refl,wet_refl]
  exact Sheet.enter_melt _ (wheel C live (m := .laur v) ⟨a,trivial⟩) _ _ _ u (fun _ _ h => h.elim)

@[reassoc]
lemma map (B : Primary) (f : A.obj ⟶ B.obj) :
    wet e A c a v p n ≫
      ((D.deckMap (A := A) (B := B) (spokes a) f c p n).localMap v.val).mapL =
    (chronicle S live).map (.laur v) d a (frost A p n) (frost B p n) (f.floe p n).hom ≫
      wet e B c a v p n := by
  subst D
  rw [wet_refl,wet_refl]
  exact Sheet.enter_map _ (wheel C live (m := .laur v) ⟨a,trivial⟩) f _ _ _ (fun _ _ h => h.elim)

@[reassoc]
lemma switch (b : BSDSpec.Laurent.Shape I) (c' : ℝ) (l : a ≤ b)
    (u : (spokes a).CanSwitch (spokes b) c c') :
    wet e A c a v p n ≫
      ((D.deckRes D (spokes a) (spokes b) A c c' p n).localMap v.val).mapL =
    (chronicle S live).move (le_refl (.laur v)) (le_refl d) l (frost A p n) ≫
      (chronicle S live).act (.laur v) d ⟨b,trivial⟩ (frost A p n) (frost A p n)
        (fun x => ((A.obj.ice p n).spin (x b.root * (x a.root)⁻¹)).hom) ≫
      wet e A c' b v p n := by
  subst D
  rw [wet_refl,wet_refl]
  exact Sheet.enter_switch_laur
    (a := wheel C live (m := .laur v) ⟨a,trivial⟩)
    (b := wheel C live (m := .laur v) ⟨b,trivial⟩)
    le_rfl (spokes_le.mpr l) u A p n

lemma catch_depth (k) :
    (chronicle S live).depth v d a (frost A p n) k ≤
      ((basin (D := D) A c a v p n).depth k).pull (wet e A c a v p n) := by
  subst D
  rw [wet_portal]
  exact Band.Hom.mapL_depth _ ((Sheet.portal_fits _ (valid live a) A c p n v.val).refl k)

lemma release_depth (k l : ℝ) (hk : k ≤ l)
    (reserve : v.val = .finite (ratPlace p) → k + Real.exp c * A.reserve p n ≤ l) :
    ((basin (D := D) A c a v p n).depth l).pull (wet e A c a v p n) ≤
      (chronicle S live).depth v d a (frost A p n) k := by
  subst D
  let D := sheet C live d
  let t := D.portal (spokes a) A c p n
  have : IsIso t := D.isIso_portal (valid live a) A c p n
  have w : ((inv t).localMap v.val).Allows l k := by
    apply (D.portal_inv_fits (valid live a) A c p n v.val).allows
    simp [Primary.credit]
    by_cases e : v.val = .finite (ratPlace p)
    · rw [e,Finsupp.single_eq_same]; exact le_sub_iff_add_le.mpr (reserve e)
    · simpa [e]
  rw [wet_portal]
  refine (Subobject.pull_mono _ (Band.Hom.mapL_depth _ w)).trans ?_
  rw [← Subobject.pull_comp,← Band.Hom.mapL_comp,← Hom.localMap_comp,
    IsIso.hom_inv_id,Hom.localMap_id,Band.Hom.mapL_id,Subobject.pull_id]

lemma gathers (hp : p ∈ S) (s : Set (Place ℚ)) (hs : s = Splaces ℚ S) :
    ∃ f : (chronicle S live).M d a (frost A p n) ⟶ (D.deck (spokes a) A c p n).M s,
      IsIso f ∧ ∀ v : (world S).V, f ≫ (D.deck (spokes a) A c p n).loc s v.val =
        (chronicle S live).expand v d a (frost A p n) ≫ wet e A c a v p n := by
  subst s; subst D
  let D := sheet C live d
  let t := D.portal (spokes a) A c p n
  have : IsIso t := D.isIso_portal (valid live a) A c p n
  let F := Panel.mero S
  have r : F.Ready t := F.ready (D.portal_fits (valid live a) A c p n)
  have r' : F.Ready (inv t) := by
    intro v k w
    apply (D.portal_inv_fits (valid live a) A c p n v).allows
    have ne : v ≠ .finite (ratPlace p) := fun h => Panel.Loose.mero hp k (h ▸ w)
    simp [Primary.credit,ne]
  refine ⟨F.map _ r, ⟨F.map _ r',?_,?_⟩, fun v => ?_⟩
  · rw [Panel.map_map,Panel.congr_map (IsIso.hom_inv_id _),Panel.map_id]
  · rw [Panel.map_map,Panel.congr_map (IsIso.inv_hom_id _),Panel.map_id]
  rw [expand_loc,wet_portal]
  exact t.mapM_loc _ _

end BSD.P4.Spec.Isobar

end OAI.NumberTheory.BirchSwinnertonDyer
