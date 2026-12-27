module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Tactic.Abel

/-! # Abelian flags and sections for grading -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-- One-step filtration with chosen (not necessarily additive nor pointed)
section coordinates. -/
structure Flag (X Q K : Type*) [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] where
  incl : K →+ X
  proj : X →+ Q
  e : X ≃ Q × K
  fst (x : X) : (e x).1 = proj x
  step (x : X) (k : K) : e (x + incl k) = (proj x, (e x).2 + k)

namespace Flag

open Function
variable {X Q K : Type*} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
variable {Y R L : Type*} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
variable (F : Flag X Q K) (G : Flag Y R L)

/-- A homomorphism of short exact sequences (commuting diagrams). -/
structure Maps (f : X →+ Y) (q : Q →+ R) (k : K →+ L) : Prop where
  proj (x) : G.proj (f x) = q (F.proj x)
  incl (a) : f (F.incl a) = G.incl (k a)

/-- Equivariance for fiber translations, with arbitrary base map q. -/
structure Respects (f : X → Y) (q : Q → R) (k : K → L) : Prop where
  proj (x) : G.proj (f x) = q (F.proj x)
  step (x a) : f (x + F.incl a) = f x + G.incl (k a)

theorem Maps.respects {F : Flag X Q K} {G : Flag Y R L} {f q k}
    (h : F.Maps G f q k) : F.Respects G f q k where
  proj := h.proj
  step _ _ := by rw [map_add, h.incl]

/-- Section. -/
def sec (q : Q) := F.e.symm (q,0)

@[simp] theorem proj_symm (p : Q × K) : F.proj (F.e.symm p) = p.1 := by
  rw [← F.fst,F.e.apply_symm_apply]

@[simp] theorem proj_sec (q : Q) : F.proj (F.sec q) = q := F.proj_symm _

@[simp] theorem e_sec (q : Q) : F.e (F.sec q) = (q,0) := F.e.apply_symm_apply _

theorem surj : Surjective F.proj := fun q => ⟨_,F.proj_sec q⟩

theorem symm_add (q : Q) (a k : K) :
    F.e.symm (q,a+k) = F.e.symm (q,a) + F.incl k := by
  apply F.e.injective
  simp [F.step]

theorem sec_add (q : Q) (a : K) :
    F.sec q + F.incl a = F.e.symm (q,a) := by
  simpa [sec] using (F.symm_add q 0 a).symm

theorem decomp (x : X) :
    F.sec (F.proj x) + F.incl (F.e x).2 = x := by
  rw [F.sec_add, ← F.fst, Prod.mk.eta, F.e.symm_apply_apply]

@[simp] theorem proj_incl (a : K) : F.proj (F.incl a) = 0 := by
  simpa [F.fst] using congrArg Prod.fst (F.step 0 a)

theorem inj : Injective F.incl := by
  intro a b h
  have e : F.e.symm (0,a) = F.e.symm (0,b) := by rw [← F.sec_add, ← F.sec_add, h]
  exact congrArg Prod.snd (F.e.symm.injective e)

theorem torsor {x y} (h : F.proj x = F.proj y) :
    x + F.incl ((F.e y).2 - (F.e x).2) = y := by
  apply F.e.injective
  rw [F.step, add_sub_cancel, h, ← F.fst]

theorem exact : Function.Exact F.incl F.proj := by
  intro x
  refine ⟨fun h => ?_, ?_⟩
  · exact ⟨(F.e x).2 - (F.e 0).2, by simpa using (F.torsor (x:=0) (y:=x) (by simp [h]))⟩
  · rintro ⟨y,rfl⟩
    apply proj_incl

theorem section_bijective (i : K →+ X) (p : X →+ Q)
    (hi : Injective i) (ex : Function.Exact i p)
    (s : Q → X) (hs : ∀ q, p (s q) = q) :
    Bijective (fun z : Q × K => s z.1 + i z.2) := by
  have comp a : p (i a) = 0 := (ex _).mpr ⟨_,rfl⟩
  constructor
  · rintro ⟨q,a⟩ ⟨r,b⟩ h
    change s q + i a = s r + i b at h
    have : q = r := by simpa [comp,hs] using congrArg p h
    subst r
    exact Prod.ext rfl (hi (add_left_cancel h))
  · intro x
    obtain ⟨a,ha⟩ := (ex (x - s (p x))).mp (by simp [hs])
    exact ⟨(p x,a), by simp [ha]⟩

/-- Constructor with prescribed section. -/
def ofSection (i : K →+ X) (p : X →+ Q) (hi : Injective i) (ex : Function.Exact i p)
    (s : Q → X) (hs : ∀ q, p (s q) = q) : Flag X Q K :=
  let a := Equiv.ofBijective _ (section_bijective i p hi ex s hs)
  have hp (q : Q) (k : K) : p (a (q,k)) = q := by
    change p (s q + i k) = q
    have c : p (i k) = 0 := (ex _).mpr ⟨_,rfl⟩
    simp [c,hs]
  { incl := i
    proj := p
    e := a.symm
    fst := by
      intro x
      obtain ⟨⟨q,k⟩,rfl⟩ := a.surjective x
      simp [hp]
    step := by
      intro x t
      obtain ⟨⟨q,k⟩,rfl⟩ := a.surjective x
      apply a.injective
      rw [a.apply_symm_apply, a.symm_apply_apply, hp]
      change s q + i k + i t = s q + i (k+t)
      rw [map_add, add_assoc] }

@[simp] theorem ofSection_sec (i : K →+ X) (p : X →+ Q) hi ex s hs :
    (ofSection i p hi ex s hs).sec = s := by
  funext q
  change s q + i 0 = s q
  simp

def ofExact (i : K →+ X) (p : X →+ Q)
    (hi : Injective i) (hp : Surjective p) (ex : Function.Exact i p) : Flag X Q K :=
  ofSection i p hi ex (fun q => (hp q).choose) (fun q => (hp q).choose_spec)

def rebase (s : Q → X) (hs : ∀ q, F.proj (s q) = q) : Flag X Q K :=

  ofSection F.incl F.proj F.inj F.exact s hs

def pair (Q K : Type*) [AddCommGroup Q] [AddCommGroup K] : Flag (Q × K) Q K where
  incl := AddMonoidHom.inr Q K
  proj := AddMonoidHom.fst Q K
  e := .refl _
  fst _ := rfl
  step _ _ := Prod.ext (add_zero _) rfl

def prod : Flag (X × Y) (Q × R) (K × L) where
  incl := F.incl.prodMap G.incl
  proj := F.proj.prodMap G.proj
  e := (F.e.prodCongr G.e).trans (Equiv.prodProdProdComm ..)
  fst _ := Prod.ext (F.fst _) (G.fst _)
  step x k := by
    rcases x with ⟨x,y⟩
    rcases k with ⟨k,l⟩
    simp [F.step,G.step]

def allQ (X : Type*) [AddCommGroup X] : Flag X X Unit where
  proj := .id _
  incl := 0
  e := (Equiv.prodPUnit _).symm
  fst _ := rfl
  step _ _ := Prod.ext (add_zero _) rfl

def allK (X : Type*) [AddCommGroup X] : Flag X Unit X where
  proj := 0
  incl := .id _
  e := (Equiv.punitProd _).symm
  fst _ := rfl
  step _ _ := rfl

def ofProj (p : X →+ Q) (hp : Surjective p) : Flag X Q p.ker :=
  ofExact p.ker.subtype p Subtype.val_injective hp (by
    intro x
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨⟨x,hx⟩,rfl⟩; exact hx⟩)

def ofIncl (i : K →+ X) (hi : Injective i) : Flag X (X ⧸ i.range) K :=
  ofExact i (QuotientAddGroup.mk' i.range) hi
    (QuotientAddGroup.mk'_surjective _) (by
      intro x
      exact QuotientAddGroup.eq_zero_iff _)

variable {F G}

theorem Respects.read {f : X → Y} {q k} (h : F.Respects G f q k) (x : X) :
    G.e (f x) =
      (q (F.e x).1, (G.e (f (F.sec (F.e x).1))).2 + k (F.e x).2) := by
  refine Prod.ext ?_ ?_
  · simp [G.fst,h.proj,F.fst]
  · rw [F.fst]
    conv_lhs => rw [← F.decomp x, h.step,G.step]

theorem Respects.add {f : X → Y} {q k} (h : F.Respects G f q k) (a b : K) :
    k (a+b) = k a + k b := by
  have t := h.step 0 (a+b)
  rw [map_add, ← add_assoc, h.step, h.step, add_assoc, ← map_add] at t
  exact G.inj (add_left_cancel t.symm)

theorem Respects.twist {f : X → Y} {q k} (h : F.Respects G f q k) (hk : Surjective k) :
    ∃ w : Q → K, ∀ x, G.e (f x) = (q (F.e x).1, k ((F.e x).2 + w (F.e x).1)) := by
  choose w hw using fun a => hk (G.e (f (F.sec a))).2
  refine ⟨w, fun x => ?_⟩
  rw [h.read x, h.add, hw, add_comm]

end Flag

section Gates

variable {X Y : Type*}

/-- Permutation on second wire controlled by first wire. -/
def control (f : X → Equiv.Perm Y) : Equiv.Perm (X × Y) where
  toFun z := (z.1, f z.1 z.2)
  invFun z := (z.1, (f z.1).symm z.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Permutation on first wire controlled by second wire. -/
def controlL (f : X → Equiv.Perm Y) : Equiv.Perm (Y × X) :=
  (Equiv.prodComm ..).trans ((control f).trans (Equiv.prodComm ..))

@[simp] theorem control_apply (f : X → Equiv.Perm Y) (z) :
    control f z = (z.1, f z.1 z.2) := rfl

@[simp] theorem control_symm (f : X → Equiv.Perm Y) (z) :
    (control f).symm z = (z.1, (f z.1).symm z.2) := rfl

@[simp] theorem controlL_apply (f : X → Equiv.Perm Y) (z) :
    controlL f z = (f z.2 z.1, z.2) := rfl

@[simp] theorem controlL_symm (f : X → Equiv.Perm Y) (z) :
    (controlL f).symm z = ((f z.2).symm z.1, z.2) := rfl

variable [AddCommGroup Y]

/-- Shear uses subtraction. -/
def shear (f : X → Y) : Equiv.Perm (X × Y) := control fun x => Equiv.subRight (f x)

def shearL (f : X → Y) : Equiv.Perm (Y × X) := controlL fun x => Equiv.subRight (f x)

@[simp] theorem shear_apply (f : X → Y) (z) : shear f z = (z.1, z.2 - f z.1) := rfl

@[simp] theorem shear_symm (f : X → Y) (z) : (shear f).symm z = (z.1, z.2 + f z.1) := rfl

@[simp] theorem shearL_apply (f : X → Y) (z) : shearL f z = (z.1 - f z.2, z.2) := rfl

@[simp] theorem shearL_symm (f : X → Y) (z) : (shearL f).symm z = (z.1 + f z.2, z.2) := rfl

def shearAdd [AddCommGroup X] (f : X →+ Y) : X × Y ≃+ X × Y where
  toEquiv := shear f
  map_add' x y := Prod.ext rfl (by simp; abel)

end Gates

namespace Flag

variable {X Q K : Type*} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
variable {Y R L : Type*} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
variable {F : Flag X Q K} {G : Flag Y R L}

def diff (X : Type*) [AddCommGroup X] : Flag (X × X) X X where
  proj := (AddMonoidHom.fst ..) - (AddMonoidHom.snd ..)
  incl := (AddMonoidHom.id _).prod (AddMonoidHom.id _)
  e := shearL id
  fst _ := rfl
  step z k := Prod.ext (by simp) rfl

/-- Same difference flag, kernel recorded by first coordinate. -/
def diff' (X : Type*) [AddCommGroup X] : Flag (X × X) X X where
  proj := (diff X).proj
  incl := (diff X).incl
  e := (shearL id).trans (shear id).symm
  fst _ := rfl
  step z k := by
    simp [diff]
    abel

@[simp] theorem diff_proj (z : X × X) : (diff X).proj z = z.1 - z.2 := rfl
@[simp] theorem diff_incl (x : X) : (diff X).incl x = (x,x) := rfl
@[simp] theorem diff_e (z : X × X) : (diff X).e z = (z.1 - z.2, z.2) := rfl
@[simp] theorem diff'_e (z : X × X) : (diff' X).e z = (z.1 - z.2, z.1) := by simp [diff']

theorem Respects.shear {f : X → Y} {q k} (h : F.Respects G f q k) :
    (F.prod G).Respects (F.prod G) (shear f) (shear q) (shear k) where
  proj z := Prod.ext rfl (by simp [prod,h.proj])
  step z a := Prod.ext rfl (by simp [prod,h.step]; abel)

theorem Respects.shearL {f : X → Y} {q k} (h : F.Respects G f q k) :
    (G.prod F).Respects (G.prod F) (shearL f) (shearL q) (shearL k) where
  proj z := Prod.ext (by simp [prod,h.proj]) rfl
  step z a := Prod.ext (by simp [prod,h.step]; abel) rfl

end Flag
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
