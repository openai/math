module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Raw

/-!
# Working with raw maps

Section comparison, transport, and lifting/descending along monic/epic raw maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y : Land} {A B C D : Box X} {i j : ℤ}

/-- A family of maps preserves sections. -/
def Passes (A B : Box X) (m : ∀ x, A.stalk x → B.stalk x) : Prop :=
  ∀ ⦃Y⦄ ⦃f : Y ⟶ X⦄ ⦃s⦄, A.Gl f s → B.Gl f (fun y ↦ m (f y) (s y))

namespace raw

section
variable {M : DG}
  (u : ∀ x, M.Hom (homAt A B x))
  (g : ∀ d, GlMap A B (fun x ↦ u x d))

/-- Give a map into the raw complex by giving it at each stalk. -/
def assemble : M.Hom (A.raw B) where
  toFun d := ⟨fun x ↦ u x d, g d, (DG.joint_const _ d).map u⟩
  map_zero' := raw.ext fun x ↦ map_zero (u x)
  map_add' d e := raw.ext fun x ↦ map_add (u x) d e
  map_deg := fun _ _ h ↦ raw.deg_iff.mpr fun x ↦ (u x).deg h
  d_map d := raw.ext fun x ↦ (u x).d_apply₀ d

@[simp] theorem assemble_apply (d x) :
    assemble u g d x = u x d := rfl

end

section
variable (m : ∀ x, A.stalk x → B.stalk x)
  (ha : ∀ x a b, m x (a+b) = m x a + m x b)
  (hd : ∀ x, DG.OfDeg (A.stalk x) (B.stalk x) i (m x))
  (h : Passes A B m)

/-- Construct a homogeneous raw map. -/
def ofDeg : A.raw B :=
  ⟨fun x ↦ DG.iHom.mkDeg i (m x) (ha x) (hd x), h,
    DG.joint_of_deg i (fun _ ↦ DG.iHom.deg_mkDeg ..)⟩

@[simp] theorem ofDeg_apply (x a) : ofDeg m ha hd h x a = m x a := rfl

theorem deg_ofDeg : (A.raw B).Deg i (ofDeg m ha hd h) :=
  deg_iff.mpr fun x ↦ DG.iHom.deg_iff.mpr (hd x)

end

section
variable (m : ∀ x, (A.stalk x).Hom (B.stalk x) i)
  (h : Passes A B (fun x ↦ m x))

/-- Construct a homogeneous cycle. -/
def ofHom : A.raw B :=
  ⟨fun x ↦ DG.iHom.ofHom (m x), h,
    DG.joint_of_deg i (fun x ↦ DG.iHom.deg_ofHom (m x))⟩

@[simp] theorem ofHom_apply (x) : ofHom m h x = DG.iHom.ofHom (m x) := rfl

theorem closed_ofHom : (ofHom m h).Closed i :=
  ⟨deg_iff.mpr fun x ↦ DG.iHom.deg_ofHom (m x),
    cycle_iff.mpr fun x ↦ DG.iHom.cycle_ofHom (m x)⟩

end

section
variable {s : Finset ℤ} (m : ∀ x, A.stalk x → B.stalk x)
  (ha : ∀ x a b, m x (a+b) = m x a + m x b)
  (hf : ∀ x, DG.iHom.Fits (A.stalk x) (B.stalk x) s (m x))
  (h : Passes A B m)

/-- Construct a raw map with prescribed finite degree support bound. -/
def ofFits : A.raw B :=
  ⟨fun x ↦ DG.iHom.mk (.mk' (m x) (ha x)) (hf x), h,
    DG.joint_iff.mpr ⟨s, fun k n x ↦
      (DG.iHom.fits_iff s).mp (hf x) k n⟩⟩

@[simp] theorem ofFits_apply (x a) : ofFits m ha hf h x a = m x a := rfl

end

variable {u : A.raw B}

theorem deg_iff' :
    (A.raw B).Deg i u ↔ ∀ x, DG.OfDeg (A.stalk x) (B.stalk x) i (u x) :=
  deg_iff.trans (forall_congr' fun _ ↦ DG.iHom.deg_iff)

theorem deg_zero_iff :
    (A.raw B).Deg 0 u ↔ ∀ x, DG.Graded (A.stalk x) (B.stalk x) (u x) :=
  deg_iff'.trans (forall_congr' fun _ ↦ DG.ofDeg_zero)

theorem cycle_iff' (h : (A.raw B).Deg i u) :
    (A.raw B).Cycle u ↔
      ∀ x a, (B.stalk x).d (u x a) = tw i (u x ((A.stalk x).d a)) :=
  cycle_iff.trans (forall_congr' fun x ↦ DG.iHom.cycle_iff' (deg_iff.mp h x))

theorem cycle_zero_iff (h : (A.raw B).Deg 0 u) :
    (A.raw B).Cycle u ↔ ∀ x a, (B.stalk x).d (u x a) = u x ((A.stalk x).d a) :=
  cycle_iff' h

theorem fits (u : A.raw B) (x) :
    DG.iHom.Fits (A.stalk x) (B.stalk x) ((A.raw B).supp u) (u x) :=
  (DG.iHom.fits_iff _).mpr fun _ n ↦
    DFunLike.congr_fun (DG.part_not_mem Finset.Subset.rfl n) x

end raw

/-! ## Section comparison -/

/-- Evaluation on sections. -/
def rsPair : DG.Pair (A.raw B) A.sec B.sec :=
  .mk' (fun u s ↦ ⟨_, u.gl s.gl⟩)
    (fun _ _ _ ↦ rfl)
    (fun u s t ↦ sec.ext fun x ↦ map_add (u x) (s x) (t x))
    (fun _ _ _ _ du ds ↦ sec.deg_iff.mpr fun x ↦
      (DG.iHom.eval ..).deg (raw.deg_iff.mp du x) (sec.deg_iff.mp ds x))
    (fun u s ↦ sec.ext fun x ↦ by
      change (B.stalk x).d (u x (s x)) =
        (A.raw B).d u x (s x) + (A.raw B).odd u x ((A.stalk x).d (s x))
      rw [raw.odd_apply]
      exact DG.iHom.d_map ..)

/-- Action on sections as a map to the internal Hom. -/
def rs : (A.raw B).Hom (A.sec.iHom B.sec) := rsPair.curry

@[simp] theorem rs_apply (u : A.raw B) (s : A.sec) (x) : rs u s x = u x (s x) := rfl
@[simp] theorem rsPair_apply (u : A.raw B) (s : A.sec) : rsPair u s = rs u s := rfl
@[simp] theorem rs_rid : rs (rid A) = DG.iHom.id A.sec := rfl
@[simp] theorem rs_comp (u : B.raw C) (v : A.raw B) :
    rs (u.comp v) = DG.iHom.comp (rs u) (rs v) := rfl

theorem rs_res (u : A.raw B) (s : A.sec) (f : Y ⟶ X) :
    rs (rp f u) (A.res f s) = B.res f (rs u s) := rfl

variable {u : A.raw B}

/-- Action of a homogeneous cycle on sections. -/
def RawMap.Closed.sec (h : u.Closed i) : A.sec.Hom B.sec i :=
  rsPair.left u h.deg h.cyc

@[simp] theorem RawMap.Closed.sec_apply (h : u.Closed i) (s) : h.sec s = rs u s := rfl

section Local
variable {f : Y ⟶ X} {s : ∀ y, B.stalk (f y)}

/-- A section value in the pointwise image lifts locally. -/
theorem Gl.lift (hs : B.Gl f s) (u : A.raw B) (P : Y.Pt → Prop)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ Y), Et g → ∀ t, A.Gl (g ≫ f) t →
      (∀ z, u (f (g z)) (t z) = s (g z)) → ∀ z, P (g z)) :
    ∀ y, s y ∈ Set.range (u (f y)) → P y := by
  suffices ∀ y a, u (f y) a = s y → P y from
    fun y h ↦ h.elim (this y)
  refine A.realize f (fun y a ↦ u (f y) a = s y → P y) ?_
  intro Z g eg t ht
  refine fun z e ↦ (u.gl ht).sep_eq (hs.res g) (fun z ↦ P (g z)) ?_ z e
  intro W d ed h
  exact k (d ≫ g) (ed.comp eg) _ (ht.res d) h

theorem Gl.loc_lift (hs : B.Gl f s) (u : A.raw B)
    (h : ∀ y, s y ∈ Set.range (u (f y))) :
    Loc Y (fun _ g ↦ ∃ t, A.Gl (g ≫ f) t ∧ ∀ z, u (f (g z)) (t z) = s (g z)) :=
  ⟨fun _ g P k z ↦ (hs.res g).lift u P
    (fun _ d ed t ht e ↦ k d ed ⟨t, ht, e⟩) z (h (g z))⟩

theorem RawMap.Monic.gl (hu : u.Monic) {t}
    (h : B.Gl f (fun y ↦ u (f y) (t y))) :
    A.Gl f t := by
  apply A.descent
  exact (h.loc_lift u (fun y ↦ ⟨_, rfl⟩)).mono fun _ g ⟨_, hs, e⟩ ↦
    hs.congr fun z ↦ hu _ (e z)

theorem RawMap.Epic.loc_lift (hu : u.Epic) (hs : B.Gl f s) :
    Loc Y (fun _ g ↦ ∃ t, A.Gl (g ≫ f) t ∧ ∀ z, u (f (g z)) (t z) = s (g z)) :=
  hs.loc_lift u (fun y ↦ hu _ (s y))

theorem RawMap.Monic.sec_injective (hu : u.Monic) :
    Function.Injective (rs u) :=
  fun _ _ e ↦ sec.ext fun x ↦ hu x (DFunLike.congr_fun e x)

theorem RawMap.Monic.sec_mem_range (hu : u.Monic) (r : B.sec) :
    r ∈ Set.range (rs u) ↔ ∀ x, r x ∈ Set.range (u x) := by
  constructor
  · rintro ⟨t,rfl⟩ x
    exact ⟨_,rfl⟩
  · intro h
    choose t e using h
    exact ⟨⟨t, hu.gl (r.gl.congr fun x ↦ (e x).symm)⟩, sec.ext e⟩

theorem RawMap.Bij.sec_bijective (hu : u.Bij) :
    Function.Bijective (rs u) :=
  ⟨hu.monic.sec_injective, fun r ↦ (hu.monic.sec_mem_range r).mpr fun x ↦ hu.epic x (r x)⟩

end Local

/-! ## Lifting and descending -/

namespace RawMap

theorem Epic.passes (hu : u.Epic) {m : ∀ x, B.stalk x → C.stalk x}
    (h : Passes A C (fun x a ↦ m x (u x a))) :
    Passes B C m := by
  intro Y f s hs
  apply C.descent
  exact (hu.loc_lift hs).mono fun _ _ ⟨_, ht, e⟩ ↦
    (h ht).congr fun z ↦ congrArg _ (e z)

theorem Monic.exists_lift (hu : u.Monic) (d : (A.raw B).Deg i u)
    (v : C.raw B) (h : ∀ x c, v x c ∈ Set.range (u x)) :
    ∃ w : C.raw A, u.comp w = v := by
  choose m e using h
  have ha (x a b) : m x (a+b) = m x a + m x b := hu x (by rw [map_add,e,e,e,map_add])
  have p : Passes C A m := fun _ _ _ hs ↦
    hu.gl ((v.gl hs).congr fun _ ↦ (e ..).symm)
  let t := ((C.raw B).supp v).image (· - i)
  have fit (x) : DG.iHom.Fits _ _ t (m x) := by
    intro k nk j c dc
    have n : k+i ∉ (C.raw B).supp v := fun h ↦ nk <|
      Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right ..⟩
    apply hu x
    rw [map_zero, show j+k = j+(k+i)-i by omega,
      ← (raw.deg_iff'.mp d x).part, e]
    exact raw.fits v x n dc
  exact ⟨raw.ofFits m ha fit p, raw.ext' e⟩

theorem Epic.lift_deg (hu : u.Epic) (d : (A.raw B).Deg i u)
    (x) {b} (db : (B.stalk x).Deg j b) :
    ∃ a, (A.stalk x).Deg (j-i) a ∧ u x a = b := by
  obtain ⟨a, rfl⟩ := hu x b
  exact ⟨_, DG.deg_part .., ((raw.deg_iff'.mp d x).part j a).symm.trans db.eq⟩

theorem Epic.exists_desc (hu : u.Epic) (d : (A.raw B).Deg i u)
    (v : A.raw C) (h : ∀ x a, u x a = 0 → v x a = 0) :
    ∃ w : B.raw C, w.comp u = v := by
  choose b e using fun x y ↦ hu x y
  let m x := fun y ↦ v x (b x y)
  have g (x a) : m x (u x a) = v x a := by
    dsimp only [m]
    rw [← sub_eq_zero, ← map_sub]
    exact h x _ (by rw [map_sub, e, sub_self])
  have ha (x y z) : m x (y+z) = m x y + m x z := by
    obtain ⟨a, rfl⟩ := hu x y
    obtain ⟨a', rfl⟩ := hu x z
    rw [← map_add, g, g, g, map_add]
  have p : Passes B C m := hu.passes fun _ _ _ hs ↦
    (v.gl hs).congr fun _ ↦ (g ..).symm
  let t := ((A.raw C).supp v).image (· - i)
  have fit (x) : DG.iHom.Fits _ _ t (m x) := by
    intro k nk j y dy
    obtain ⟨a, da, rfl⟩ := hu.lift_deg d x dy
    rw [g, show j+k=j-i+(k+i) by omega]
    refine raw.fits v x ?_ da
    exact fun h ↦ nk <| Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right ..⟩
  exact ⟨raw.ofFits m ha fit p, raw.ext' g⟩

theorem Bij.exists_inv (hu : u.Bij) (d : (A.raw B).Deg i u) :
    ∃ v : B.raw A, u.comp v = rid B ∧ v.comp u = rid A := by
  obtain ⟨v, e⟩ := hu.monic.exists_lift d (rid B) (fun x _ ↦ hu.epic x _)
  refine ⟨v, e, hu.monic.cancel ?_⟩
  rw [← raw.comp_assoc, e, raw.rid_comp, raw.comp_rid]

theorem monic_of_split (v : B.raw A) (h : v.comp u = rid A) : u.Monic := by
  intro x
  have : Function.LeftInverse (v x) (u x) := fun a ↦
    congrArg (fun w : A.raw A ↦ w x a) h
  exact this.injective

theorem epic_of_split (v : B.raw A) (h : u.comp v = rid B) : u.Epic :=
  fun x b ↦ ⟨v x b, congrArg (fun w : B.raw B ↦ w x b) h⟩

theorem bij_of_inv (v : B.raw A) (h : u.comp v = rid B) (h' : v.comp u = rid A) :
    u.Bij :=
  (monic_of_split v h').bij (epic_of_split v h)

theorem Bij.exists_inv_closed (hu : u.Bij) (d : u.Closed i) :
    ∃ v : B.raw A, v.Closed (-i) ∧ u.comp v = rid B ∧ v.comp u = rid A := by
  obtain ⟨v, e, e'⟩ := hu.exists_inv d.deg
  exact ⟨v, hu.monic.closed d (by rw [e, add_neg_cancel]; exact closed_rid _), e, e'⟩

variable {v : B.raw C}

theorem Exact.exists_lift (s : u.Exact v) (m : u.Monic) (d : (A.raw B).Deg i u)
    {w : D.raw B} (h : v.comp w = 0) :
    ∃ t, u.comp t = w :=
  m.exists_lift d _ fun x a ↦
    (s x _).mp (congrArg (fun t : D.raw C ↦ t x a) h)

theorem Exact.exists_desc (s : u.Exact v) (m : v.Epic) (d : (B.raw C).Deg i v)
    {w : B.raw D} (h : w.comp u = 0) :
    ∃ t : C.raw D, t.comp v = w :=
  m.exists_desc d _ fun x b e ↦ by
    obtain ⟨a, rfl⟩ := (s x b).mp e
    exact congrArg (fun t : A.raw D ↦ t x a) h

theorem SES.exists_lift (s : u.SES v) {w : D.raw B} (h : v.comp w = 0) :
    ∃ t, u.comp t = w :=
  s.exact.exists_lift s.monic s.left.deg h

theorem SES.exists_desc (s : u.SES v) {w : B.raw D} (h : w.comp u = 0) :
    ∃ t : C.raw D, t.comp v = w :=
  s.exact.exists_desc s.epic s.right.deg h

theorem SES.exists_lift_closed (s : u.SES v) {w : D.raw B}
    (cw : w.Closed i) (h : v.comp w = 0) :
    ∃ t : D.raw A, t.Closed i ∧ u.comp t = w := by
  obtain ⟨t, rfl⟩ := s.exists_lift h
  exact ⟨t, s.monic.closed₀ s.left cw, rfl⟩

theorem SES.exists_desc_closed (s : u.SES v) {w : B.raw D}
    (cw : w.Closed i) (h : w.comp u = 0) :
    ∃ t : C.raw D, t.Closed i ∧ t.comp v = w := by
  obtain ⟨t, rfl⟩ := s.exists_desc h
  exact ⟨t, s.epic.closed₀ s.right cw, rfl⟩

theorem Exact.sec (s : u.Exact v) (m : u.Monic) :
    Function.Exact (rs u) (rs v) :=
  fun _ ↦ (sec.ext_iff.trans
    (forall_congr' fun x ↦ s x _)).trans (m.sec_mem_range _).symm

end RawMap
end Box
end BSD.Moon

/-! ## Transport -/

namespace BSD.Moon

open Plate

section
variable {M N L : DG}

/-- Change DG by equality. -/
def castDG (h : M = N) : M.Hom N :=
  h ▸ M.id

@[simp] theorem castDG_rfl : castDG (rfl : M = M) = M.id := rfl

@[simp] theorem castDG_trans (h : M = N) (h' : N = L) (a) :
    castDG h' (castDG h a) = castDG (h.trans h') a := by
  subst N L; rfl

theorem castDG_bijective (h : M = N) : Function.Bijective (castDG h) := by
  subst N
  exact Function.bijective_id

theorem castDG_eq_iff (h : M = N) (a b) :
    castDG h a = b ↔ a = castDG h.symm b := by
  subst N; rfl

theorem castDG_eq_heq (h : M = N) (a b) :
    castDG h a = b ↔ HEq a b := by
  subst N; exact heq_iff_eq.symm

variable {I : Sort*} (S T : I → DG) {i j : I}

/-- Transport to an equal-index fiber. -/
abbrev alongDG (h : i = j) : (S i).Hom (S j) :=
  castDG (congrArg S h)

theorem alongDG_dep (a : ∀ i, S i) (h : i = j) : alongDG S h (a i) = a j := by
  cases h; rfl

theorem alongDG_natural (m : ∀ i, S i → T i) (h : i = j) (a) :
    alongDG T h (m i a) = m j (alongDG S h a) := by
  cases h; rfl

end

variable {X Y : Land}

theorem atPt {f g : Y ⟶ X} (h : f = g) (y) : f y = g y := by rw [h]

namespace Box

variable {A B C : Box X} {x x' : X.Pt} {f g : Y ⟶ X}

/-- Stalk transport. -/
abbrev castStalk (A : Box X) (h : x = x') : (A.stalk x).Hom (A.stalk x') :=
  alongDG A.stalk h

theorem castStalk_sec (h : x = x') (s : A.sec) :
    A.castStalk h (s x) = s x' :=
  alongDG_dep _ s h

theorem castStalk_raw (h : x = x') (u : A.raw B) (a) :
    B.castStalk h (u x a) = u x' (A.castStalk h a) :=
  alongDG_natural _ _ (fun x ↦ u x) h a

theorem Sub.castStalk_mem (S : A.Sub) (h : x = x') (a) :
    A.castStalk h a ∈ S x' ↔ a ∈ S x := by cases h; rfl

/-- Equality as raw map. -/
def reqTo (h : A = B) : A.raw B :=
  raw.ofHom (fun x ↦ alongDG (fun A ↦ A.stalk x) h)
    (by cases h; exact fun _ _ _ p ↦ p)

theorem reqTo_apply (h : A = B) (x a) :
    reqTo h x a = alongDG (fun A ↦ A.stalk x) h a := rfl

@[simp] theorem reqTo_rfl : reqTo (rfl : A = A) = rid A := rfl

theorem closed_reqTo (h : A = B) : (reqTo h).Closed 0 := raw.closed_ofHom ..

theorem bij_reqTo (h : A = B) : (reqTo h).Bij :=
  fun _ ↦ castDG_bijective _

@[simp] theorem reqTo_comp (h : A = B) (k : B = C) :
    (reqTo k).comp (reqTo h) = reqTo (h.trans k) := by subst B C; rfl

theorem rp_reqTo (h : A = B) :
    rp f (reqTo h) = reqTo (congrArg (pull f) h) := rfl

/-- Change pullback along equal maps. -/
abbrev rebase (h : f = g) (A : Box X) : (pull f A).raw (pull g A) :=
  reqTo (congrArg (fun f ↦ pull f A) h)

theorem rebase_apply (h : f = g) (y a) :
    rebase h A y a = A.castStalk (atPt h y) a := rfl

theorem rebase_natural (h : f = g) (u : A.raw B) :
    (rebase h B).comp (rp f u) = (rp g u).comp (rebase h A) := by
  cases h; rfl

theorem rebase_res (h : f = g) (s : A.sec) :
    rs (rebase h A) (A.res f s) = A.res g s := by cases h; rfl

theorem Gl.rebase {s} (hs : A.Gl f s) (h : f = g) :
    A.Gl g (fun y ↦ A.castStalk (atPt h y) (s y)) := by
  cases h; exact hs

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
