module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
# Presheaves on étale tests; displaying the associated box
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z W : Land} {A B : Box X} {f : Y ⟶ X} {g : Z ⟶ X} {k : W ⟶ X}

/-- Restriction along a commuting triangle. -/
def restrict (A : Box X) (a : Z ⟶ Y) (h : a ≫ f = g) :
    (pull f A).sec.Hom (pull g A).sec :=
  (closed_reqTo (congrArg (fun t ↦ pull t A) h)).sec.comp ((pull f A).res a)

theorem restrict_apply (a : Z ⟶ Y) (h : a ≫ f = g)
    (s : (pull f A).sec) (z) :
    A.restrict a h s z = A.castStalk (atPt h z) (s (a z)) := by
  cases h
  rfl

theorem restrict_rfl (a : Z ⟶ Y) :
    A.restrict (f := f) a rfl = (pull f A).res a := rfl

theorem restrict_comp (a : Z ⟶ Y) (b : W ⟶ Z)
    (h : a ≫ f = g) (t : b ≫ g = k) (s : (pull f A).sec) :
    A.restrict b t (A.restrict a h s) =
      A.restrict (b ≫ a) (by rw [Category.assoc, h, t]) s := by
  cases h; cases t; rfl

theorem rs_restrict (a : Z ⟶ Y) (h : a ≫ f = g)
    (u : A.raw B) (s : (pull f A).sec) :
    rs (rp g u) (A.restrict a h s) = B.restrict a h (rs (rp f u) s) := by
  cases h; rfl

/-- Uniformly bounded below presheaf of complexes on étale tests. -/
structure Pre (X : Land) where
  obj : ∀ ⦃Y⦄ (f : Y ⟶ X), Et f → DG
  res : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) ⦃Z⦄ (g : Z ⟶ Y) (hg : Et g),
    (obj f hf).Hom (obj (g ≫ f) (hg.comp hf))
  res_id : ∀ ⦃Y⦄ (f : Y ⟶ X) hf s, res f hf (𝟙 Y) (.id _) s = s
  res_comp : ∀ ⦃Y⦄ (f : Y ⟶ X) hf ⦃Z⦄ (g : Z ⟶ Y) (hg : Et g)
    ⦃W⦄ (k : W ⟶ Z) (hk : Et k) s,
    res (g ≫ f) (hg.comp hf) k hk (res f hf g hg s) = res f hf (k ≫ g) (hk.comp hg) s
  bdd : ∃ i, ∀ ⦃Y⦄ (f : Y ⟶ X) hf, (obj f hf).GE i

variable {P : Pre X}

namespace Pre

variable (P)

def restrict (hf : Et f) (hg : Et g) (a : Z ⟶ Y) (h : a ≫ f = g) :
    (P.obj f hf).Hom (P.obj g hg) := by
  cases h
  exact P.res f hf a (.of_comp hg hf)

theorem restrict_rfl (hf : Et f) (a : Z ⟶ Y) (hg : Et (a ≫ f)) :
    P.restrict hf hg a rfl = P.res f hf a (.of_comp hg hf) := rfl

theorem restrict_id (hf : Et f) (s) :
    P.restrict hf hf (𝟙 Y) rfl s = s :=
  P.res_id f hf s

theorem restrict_comp (hf : Et f) (hg : Et g) (hk : Et k) (a : Z ⟶ Y) (b : W ⟶ Z)
    (h : a ≫ f = g) (t : b ≫ g = k) (s : P.obj f hf) :
    P.restrict hg hk b t (P.restrict hf hg a h s) =
      P.restrict hf hk (b ≫ a) (by rw [Category.assoc, h, t]) s := by
  cases h; cases t
  exact P.res_comp f hf a (.of_comp hg hf) b (.of_comp hk hg) s

end Pre

/-- A exhibits the associated sheaf of P, via reading presheaf sections
as sections. Stalk-isomorphism criterion. -/
structure Display (P : Pre X) (A : Box X) where
  read : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f), (P.obj f hf).Hom (pull f A).sec
  natural : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) ⦃Z⦄ (g : Z ⟶ Y) (hg : Et g) s,
    read (g ≫ f) (hg.comp hf) (P.res f hf g hg s) =
      (pull f A).res g (read f hf s)
  realize : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) (R : ∀ y, A.stalk (f y) → Prop),
    (∀ ⦃Z⦄ (g : Z ⟶ Y) (hg : Et g) s z, R (g z) (read (g ≫ f) (hg.comp hf) s z)) →
      ∀ y a, R y a
  sep : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s (R : Y.Pt → Prop),
    (∀ ⦃Z⦄ (g : Z ⟶ Y) (hg : Et g), P.res f hf g hg s = 0 → ∀ z, R (g z)) →
      ∀ y, read f hf s y = 0 → R y

/-- Presheaf of sections on étale tests. -/
@[instance_reducible]
def presheaf (A : Box X) : Pre X where
  obj _ f _ := (pull f A).sec
  res _ f _ _ g _ := (pull f A).res g
  res_id _ _ _ _ := rfl
  res_comp _ _ _ _ _ _ _ _ _ _ := rfl
  bdd := A.bdd.imp (fun _ h _ f _ ↦ RawGE.sec (fun y ↦ h (f y)))

def display (A : Box X) : Display A.presheaf A where
  read _ f _ := (pull f A).sec.id
  natural _ _ _ _ _ _ _ := rfl
  realize _ f _ R h := A.realize f R (fun _ g hg s hs ↦ h g hg ⟨s,hs⟩)
  sep _ f _ s R h := A.sep f s.gl R (fun _ g hg k ↦ h g hg (sec.ext k))

theorem display_read (A : Box X) (hf : Et f) (s) : A.display.read f hf s = s := rfl

namespace Display

variable (D : Display P A)

theorem natural_apply (f : Y ⟶ X) (hf : Et f) (a : Z ⟶ Y) (ha : Et a) (s z) :
    D.read (a ≫ f) (ha.comp hf) (P.res f hf a ha s) z = D.read f hf s (a z) := by
  rw [D.natural]; rfl

theorem natural_restrict (hf : Et f) (hg : Et g) (a : Z ⟶ Y) (h : a ≫ f = g) (s) :
    D.read g hg (P.restrict hf hg a h s) =
      A.restrict a h (D.read f hf s) := by
  cases h
  exact D.natural f hf a (.of_comp hg hf) s

theorem germ_ind (R : ∀ x, A.stalk x → Prop)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s y, R (f y) (D.read f hf s y)) :
    ∀ x a, R x a :=
  D.realize (𝟙 X) (.id _) R h

theorem germ_ind₂ (R : ∀ x, A.stalk x → A.stalk x → Prop)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s t y,
      R (f y) (D.read f hf s y) (D.read f hf t y)) :
    ∀ x a b, R x a b := by
  refine D.germ_ind (fun x a ↦ ∀ b, R x a b) fun Y f hf s ↦
    D.realize f hf (fun y ↦ R (f y) (D.read f hf s y)) ?_
  intro Z g hg t z
  rw [← D.natural_apply f hf g hg]
  exact h (g ≫ f) (hg.comp hf) _ _ z

theorem sep_eq (hf : Et f) (s t) (R : Y.Pt → Prop)
    (h : ∀ ⦃Z⦄ (a : Z ⟶ Y) (ha : Et a),
      P.res f hf a ha s = P.res f hf a ha t → ∀ z, R (a z))
    (y) (e : D.read f hf s y = D.read f hf t y) : R y := by
  refine D.sep f hf (s-t) R ?_ y ?_
  · intro Z a ha k
    rw [map_sub, sub_eq_zero] at k
    exact h a ha k
  · rw [map_sub, sec.sub_apply, sub_eq_zero]; exact e

/-- Recursion into a stalk family. -/
theorem exists_stalkMap (S : X.Pt → DG)
    (m : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f), (P.obj f hf) → ∀ y, S (f y))
    (nat : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) ⦃Z⦄ (a : Z ⟶ Y) (ha : Et a) s z,
      m (a ≫ f) (ha.comp hf) (P.res f hf a ha s) z = m f hf s (a z)) :
    ∃ v : ∀ x, A.stalk x → S x,
      ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s y, v (f y) (D.read f hf s y) = m f hf s y := by
  have cmp {Y} (f : Y ⟶ X) (hf : Et f) s t y
      (eq : D.read f hf s y = D.read f hf t y) :
      m f hf s y = m f hf t y :=
    D.sep_eq hf s t (fun y ↦ m f hf s y = m f hf t y)
      (fun _ a ha h z ↦ by rw [← nat f hf a ha, ← nat f hf a ha, h]) y eq
  have res {Y Z} {f : Y ⟶ X} {g : Z ⟶ X} (hf : Et f) (hg : Et g)
      (a : Z ⟶ Y) (h : a ≫ f = g) (s z) :
      m g hg (P.restrict hf hg a h s) z = alongDG S (atPt h z) (m f hf s (a z)) := by
    cases h
    exact nat f hf a (.of_comp hg hf) s z
  let R := fun (x : X.Pt) (u : A.stalk x) ↦
    ∃ v, ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s y (h : x = f y),
      A.castStalk h u = D.read f hf s y → alongDG S h v = m f hf s y
  have t : ∀ x u, R x u := by
    refine D.germ_ind R ?_
    intro Y f hf s y
    refine ⟨m f hf s y, ?_⟩
    intro Z g hg t z h eq
    obtain ⟨W, a, b, w, hb, sq, rfl, rfl⟩ := hf.common g h
    refine (res hf (hb.comp hg) a sq s w).symm.trans (Eq.trans ?_ (nat g hg b hb t w))
    apply cmp
    rw [D.natural_restrict, D.natural_apply, restrict_apply]
    exact eq
  choose v hv using t
  exact ⟨v, fun _ f hf s y ↦ hv (f y) (D.read f hf s y) f hf s y rfl rfl⟩

theorem germ_ind_deg (i : ℤ) (R : ∀ x, A.stalk x → Prop)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s, (P.obj f hf).Deg i s →
      ∀ y, R (f y) (D.read f hf s y)) :
    ∀ x a, (A.stalk x).Deg i a → R x a := by
  refine D.germ_ind (fun x a ↦ (A.stalk x).Deg i a → R x a) ?_
  intro Y f hf s y hs
  have r := h f hf _ ((P.obj f hf).deg_part i s) y
  rw [← DG.Hom.part_apply₀, sec.part_apply] at r
  rw [← hs.eq]
  exact r

include D in
theorem passes {v : ∀ x, A.stalk x → B.stalk x}
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s,
      B.Gl f (fun y ↦ v (f y) (D.read f hf s y))) :
    Passes A B v :=
  fun _ _ _ hg ↦ B.descent _ <| hg.loc
    (fun _ f t ↦ B.Gl f (fun y ↦ v (f y) (t y)))
    (fun _ _ _ p _ a ↦ p.res a)
    (fun R k ↦ D.germ_ind R (fun _ f hf s ↦
      k f hf _ (D.read f hf s).gl (h f hf s)))

theorem raw_ext {u v : A.raw B}
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s,
      rs (rp f u) (D.read f hf s) = rs (rp f v) (D.read f hf s)) :
    u = v :=
  raw.ext' (D.germ_ind (fun x a ↦ u x a = v x a)
    fun _ f hf s y ↦ DFunLike.congr_fun (h f hf s) y)

/-- Homogeneous maps out of an associated sheaf. -/
theorem exists_raw (i : ℤ)
    (m : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f), P.obj f hf → (pull f B).sec)
    (add : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s t, m f hf (s+t) = m f hf s + m f hf t)
    (deg : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f),
      (P.obj f hf).OfDeg (pull f B).sec i (m f hf))
    (nat : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) ⦃Z⦄ (a : Z ⟶ Y) (ha : Et a) s,
      m (a ≫ f) (ha.comp hf) (P.res f hf a ha s) = (pull f B).res a (m f hf s)) :
    ∃ u, (A.raw B).Deg i u ∧
      ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s, rs (rp f u) (D.read f hf s) = m f hf s := by
  obtain ⟨v, hv⟩ := D.exists_stalkMap B.stalk (fun _ f hf s y ↦ m f hf s y)
    (fun _ f hf _ a ha s z ↦ DFunLike.congr_fun (nat f hf a ha s) z)
  refine ⟨raw.ofDeg (i := i) v ?_ ?_ ?_, raw.deg_ofDeg ..,
    fun _ f hf s ↦ sec.ext (hv f hf s)⟩
  · refine D.germ_ind₂ (fun x a b ↦ v x (a+b) = v x a + v x b)
      fun _ f hf s t y ↦ ?_
    have e := hv f hf (s+t) y
    rw [map_add, add] at e
    rw [hv, hv]
    exact e
  · intro x j a d
    refine D.germ_ind_deg j (fun x a ↦ (B.stalk x).Deg (j+i) (v x a)) ?_ x a d
    intro Y f hf s ds y
    rw [hv]
    exact sec.deg_iff.mp (deg f hf ds) y
  · exact D.passes fun _ f hf s ↦ (show B.Gl f _ from (m f hf s).gl).congr
      (fun y ↦ (hv f hf s y).symm)

theorem exists_closed (i : ℤ)
    (m : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f), (P.obj f hf).Hom (pull f B).sec i)
    (nat : ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) ⦃Z⦄ (a : Z ⟶ Y) (ha : Et a) s,
      m (a ≫ f) (ha.comp hf) (P.res f hf a ha s) = (pull f B).res a (m f hf s)) :
    ∃ u : A.raw B, u.Closed i ∧
      ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s, rs (rp f u) (D.read f hf s) = m f hf s := by
  obtain ⟨u, d, h⟩ := D.exists_raw i (fun _ f hf ↦ m f hf)
    (fun _ _ _ ↦ map_add _) (fun _ f hf ↦ (m f hf).map_deg) nat
  refine ⟨u, ⟨d, (raw.cycle_iff' d).mpr ?_⟩, h⟩
  refine D.germ_ind _ ?_
  intro Y f hf s y
  have e := (m f hf).d_apply s
  rw [← h, ← h, ← DG.Hom.d_apply₀] at e
  have ey := DFunLike.congr_fun e y
  rw [sec.tw_apply] at ey
  exact ey

theorem local_surj (hf : Et f) (s : (pull f A).sec) (R : Y.Pt → Prop)
    (h : ∀ ⦃Z⦄ (a : Z ⟶ Y) (ha : Et a),
      (pull f A).res a s ∈ Set.range (D.read (a ≫ f) (ha.comp hf)) →
        ∀ z, R (a z)) :
    ∀ y, R y := by
  intro y
  refine D.realize f hf (fun y u ↦ u = s y → R y) ?_ y (s y) rfl
  intro Z a ha t z e
  refine (show A.Gl _ _ from (D.read _ (ha.comp hf) t).gl).sep_eq
    ((show A.Gl f _ from s.gl).res a) (fun z ↦ R (a z)) ?_ z e
  intro W b hb eq
  refine h (b ≫ a) (hb.comp ha) ⟨P.res _ (ha.comp hf) b hb t, sec.ext fun w ↦ ?_⟩
  exact (D.natural_apply _ (ha.comp hf) b hb t w).trans (eq w)

theorem unique (E : Display P B) :
    ∃ u : A.raw B, u.Closed 0 ∧ u.Bij ∧
      ∀ ⦃Y⦄ (f : Y ⟶ X) (hf : Et f) s, rs (rp f u) (D.read f hf s) = E.read f hf s := by
  obtain ⟨u, d, h⟩ := D.exists_closed 0 E.read E.natural
  obtain ⟨v, -, k⟩ := E.exists_closed 0 D.read D.natural
  refine ⟨u, d, RawMap.bij_of_inv v (E.raw_ext ?_) (D.raw_ext ?_), h⟩ <;>
    intros <;> simp [raw.rp_comp, h, k, rp_rid]

include D

theorem ge (i) (h : ∀ ⦃Y⦄ (f : Y ⟶ X) hf, (P.obj f hf).GE i) :
    A.RawGE i := by
  intro x j hj
  refine D.germ_ind_deg j (fun _ a ↦ a = 0) ?_ x
  intro Y f hf s d y
  rw [h f hf hj d, map_zero]; rfl

theorem le (i) (h : ∀ ⦃Y⦄ (f : Y ⟶ X) hf, (P.obj f hf).LE i) :
    A.RawLE i := by
  intro x j hj
  refine D.germ_ind_deg j (fun _ a ↦ a = 0) ?_ x
  intro Y f hf s d y
  rw [h f hf hj d, map_zero]; rfl

theorem single (i) (h : ∀ ⦃Y⦄ (f : Y ⟶ X) hf, (P.obj f hf).Single i) :
    A.RawSingle i :=
  D.germ_ind (fun x a ↦ (A.stalk x).Deg i a) (fun _ f hf s y ↦
    sec.deg_iff.mp ((D.read f hf).deg₀ (h f hf s)) y)

end Display
end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
