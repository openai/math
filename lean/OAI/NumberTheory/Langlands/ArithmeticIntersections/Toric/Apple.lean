module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site.SiteBasis
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Additional markers (not part of final emitter data)

To let the first-phase search use markers beyond the toric sites, work
with all points of the projective line, each equipped with a scope of
fields over which it is presented in unimodular coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open _root_.NumberField LinearAlgebra.Langlands.BinaryJet

local notation "A" => AlgClosure ℚ

@[ext]
structure Apple where
  value : Option A
  deriving Inhabited

def Site.apple (p : Site) : Apple := ⟨p.value⟩

lemma Site.apple_injective : Function.Injective apple :=
  fun _ _ e => value_injective (congrArg Apple.value e)

namespace Apple

def Classic (P : Apple) : Prop := ∃ p : Site, p.apple = P
def origin := Site.origin.apple
def infinity := Site.infinity.apple

def galois (σ : AbsGal ℚ) (P : Apple) : Apple :=
  ⟨P.value.map σ⟩

variable {P Q : Apple} {F E : LField}

@[simp] lemma galois_one (P : Apple) : galois 1 P = P := by
  rcases P with ⟨_|_⟩ <;> rfl

lemma galois_mul (P : Apple) (σ τ : AbsGal ℚ) :
    galois (σ * τ) P = galois σ (galois τ P) := by
  rcases P with ⟨_|_⟩ <;> rfl

@[simp] lemma galois_site (p : Site) (σ : AbsGal ℚ) :
    galois σ p.apple = (p.galois σ).apple :=
  Apple.ext (Site.value_galois p σ).symm

lemma finite_conjugates (P : Apple) : (Set.range (galois · P)).Finite := by
  rcases P with ⟨_|x⟩
  · exact Set.finite_range_const (c := (⟨none⟩ : Apple))
  obtain ⟨F,y,rfl⟩ := GField.exists_emb x
  exact (Set.finite_range fun c : F.G => (⟨some (F.emb (c y))⟩ : Apple)).subset
    (Set.range_subset_iff.mpr fun σ => ⟨F.proj σ,by dsimp; rw [F.emb_proj]; rfl⟩)

abbrev φ (e : F ≤ E) := RingOfIntegers.mapRingHom (LField.incl e)
def κ (F : LField) : 𝓞 F →+* A := F.emb.comp (algebraMap (𝓞 F) F)
@[simp] lemma κ_φ (e : F ≤ E) (x : 𝓞 F) : κ E (φ e x) = κ F x :=
  LField.emb_incl e _

lemma κ_inj (F : LField) : Function.Injective (κ F) :=
  F.emb.injective.comp Subtype.val_injective

def Line (P : Apple) (d n : A) : Prop :=
  match P.value with
  | none => d = 0
  | some x => n = d * x

def Present (P : Apple) : Prop :=
  ∃ (F : LField) (B D : M (𝓞 F)), B * D = 1 ∧ P.Line (κ F (B 0 0)) (κ F (B 0 1))

structure Form where
  over : LField → Prop
  b (F : LField) : M (𝓞 F)
  d (F : LField) : M (𝓞 F)
  ht : ℝ

structure Ok (P : Apple) (L : Form) : Prop where
  nonneg : 0 ≤ L.ht
  valid {F : LField} : L.over F → L.b F * L.d F = 1 ∧
    P.Line (κ F (L.b F 0 0)) (κ F (L.b F 0 1))
  bound {F : LField} : L.over F → ∀ (f : 𝓞 F →+* ℂ) i j,
    ‖f (L.b F i j)‖ ≤ Real.exp L.ht ∧ ‖f (L.d F i j)‖ ≤ Real.exp L.ht
  mono {F E : LField} : L.over F → ∀ e : F ≤ E, L.over E ∧ (L.b F).map (φ e) = L.b E
  above : P.Present → ∃ F, L.over F

def old (p : Site) : Form where
  over := p.Over
  b F := p.basis F
  d F := p.dual F
  ht := p.height

lemma ok_old (p : Site) : Ok p.apple (old p) where
  nonneg := p.height_nonneg
  bound hp f i j := ⟨Site.Over.norm_basis hp f i j, Site.Over.norm_dual hp f i j⟩
  valid {F} hp := by
    refine ⟨Site.Over.inv hp, ?_⟩

    change p.Over F at hp
    change Line p.apple (F.emb (p.basis F 0 0)) (F.emb (p.basis F 0 1))
    rw [Site.basis_den, Site.basis_num, Site.emb_den', hp.emb_num']
    by_cases eq : p = .infinity
    · subst p; rfl
    · simp [Line, Site.apple, Site.value_eq eq, mul_div_cancel₀ _ (Site.den_ne_zero eq)]
  above _ := by
    obtain ⟨F,y,h⟩ := GField.exists_emb p.num
    exact ⟨F, by rw [old]; change p.num ∈ F.subfield; rw [← h]; exact LField.emb_mem_subfield ..⟩
  mono {F E} hp e := by
    change p.Over F at hp
    refine ⟨hp.mono e, ?_⟩
    change (p.basis F).map _ = p.basis E
    have z : φ e (p.zeta F) = p.zeta E := by
      apply κ_inj
      rw [κ_φ]
      exact hp.phase.emb_eval'.trans (hp.mono e).phase.emb_eval'.symm
    unfold Site.basis
    rw [Matrix.map_mul]
    congr 1
    · ext i j : 2
      simp
    · ext i j : 2
      fin_cases i <;> fin_cases j <;> simp [Site.twist,z]

lemma form_exists (P : Apple) : ∃ L, Ok P L := by
  classical
  by_cases h : P.Present
  swap
  · exact ⟨⟨fun _ => False,0,0,0⟩, le_rfl, nofun, nofun, nofun, fun hp => (h hp).elim⟩
  obtain ⟨F,B,D,inv,l⟩ := h
  let t (z : (𝓞 F →ₐ[ℤ] ℂ) × Fin 2 × Fin 2) :=
    max ‖z.1 (B z.2.1 z.2.2)‖ ‖z.1 (D z.2.1 z.2.2)‖
  obtain ⟨x,hx⟩ := (Set.finite_range t).bddAbove
  refine ⟨⟨(F ≤ ·), fun E => if e : F ≤ E then B.map (φ e) else 0,
    fun E => if e : F ≤ E then D.map (φ e) else 0, max x 0⟩,
    le_max_right .., ?_, ?_, ?_, fun _ => ⟨F,le_rfl⟩⟩
  · intro E e; change F ≤ E at e
    simp [e, ← Matrix.map_mul,inv,l]
  · intro E e f i j; change F ≤ E at e
    simp only [e, dite_true,Matrix.map_apply]
    rw [← max_le_iff]
    refine le_trans (hx (Set.mem_range_self ((f.comp (φ e)).toIntAlgHom,i,j))) ?_
    linarith [Real.add_one_le_exp (max x 0), le_max_left x 0]
  · intro E G e i; change F ≤ E at e
    refine ⟨e.trans i, ?_⟩
    simp only [e,e.trans i,dite_true]
    refine Matrix.ext fun a b => ?_
    apply κ_inj
    simp

open Classical in
def form (P : Apple) : Form :=
  if h : P.Classic then old h.choose else (form_exists P).choose

lemma form_old (p : Site) : form p.apple = old p := by
  have h : p.apple.Classic := ⟨p,rfl⟩
  rw [form,dite_eq_left h, Site.apple_injective h.choose_spec]

lemma ok (P : Apple) : Ok P (form P) := by
  by_cases h : P.Classic
  · obtain ⟨p,rfl⟩ := h
    rw [form_old]
    exact ok_old p
  · rw [form,dite_eq_right h]
    exact (form_exists P).choose_spec

def Over (P : Apple) (F : LField) : Prop := ∀ σ, (form (galois σ P)).over F
def basis (F : LField) (P : Apple) := P.form.b F
def dual (F : LField) (P : Apple) := P.form.d F
def height (P : Apple) : ℝ := ⨆ σ, (form (galois σ P)).ht
def num' (F : LField) (P : Apple) := P.basis F 0 1
def den' (F : LField) (P : Apple) := P.basis F 0 0

lemma le_height (P : Apple) (σ : AbsGal ℚ) :
    (galois σ P).form.ht ≤ P.height := by
  refine le_ciSup (f := fun τ => (galois τ P).form.ht) ?_ σ
  simpa [← Set.range_comp,Function.comp_def] using
    ((finite_conjugates P).image fun Q => Q.form.ht).bddAbove

lemma form_le (P : Apple) : P.form.ht ≤ P.height := by simpa using le_height P 1

lemma height_nonneg (P : Apple) : 0 ≤ P.height := P.ok.nonneg.trans P.form_le

lemma height_galois (P : Apple) (σ : AbsGal ℚ) : (galois σ P).height = P.height := by
  apply le_antisymm
  · refine ciSup_le fun τ => ?_
    rw [← galois_mul]
    exact le_height ..
  · refine ciSup_le fun τ => ?_
    simpa [← galois_mul] using le_height (galois σ P) (τ * σ⁻¹)

lemma Over.mono (hp : P.Over F) (e : F ≤ E) : P.Over E :=
  fun _ => ((ok _).mono (hp _) e).1

lemma Over.gal (hp : P.Over F) (σ) : (galois σ P).Over F := by
  intro τ; rw [← galois_mul]; exact hp _

lemma Over.form (hp : P.Over F) : P.form.over F := by simpa using hp 1

lemma Over.inv (hp : P.Over F) : P.basis F * P.dual F = 1 :=
  (P.ok.valid hp.form).1

lemma Over.line (hp : P.Over F) : P.Line (κ F (P.den' F)) (κ F (P.num' F)) :=
  (P.ok.valid hp.form).2

lemma Over.norm_basis (hp : P.Over F) (f : 𝓞 F →+* ℂ) (i j) :
    ‖f (P.basis F i j)‖ ≤ Real.exp P.height :=
  (P.ok.bound hp.form f i j).1.trans (Real.exp_le_exp.mpr P.form_le)
lemma Over.norm_dual (hp : P.Over F) (f : 𝓞 F →+* ℂ) (i j) :
    ‖f (P.dual F i j)‖ ≤ Real.exp P.height :=
  (P.ok.bound hp.form f i j).2.trans (Real.exp_le_exp.mpr P.form_le)

lemma Over.incl (hp : P.Over F) (e : F ≤ E) : (P.basis F).map (φ e) = P.basis E :=
  (P.ok.mono hp.form e).2

@[simp] lemma basis_site (p : Site) : p.apple.basis F = p.basis F := by
  rw [basis,form_old]; rfl

@[simp] lemma dual_site (p : Site) : p.apple.dual F = p.dual F := by
  rw [dual,form_old]; rfl

@[simp] lemma num'_site (p : Site) : p.apple.num' F = p.num' F := by
  rw [num',basis_site,Site.basis_num]

@[simp] lemma den'_site (p : Site) : p.apple.den' F = p.den' F := by
  rw [den',basis_site,Site.basis_den]

@[simp] lemma height_site (p : Site) : p.apple.height = p.height := by
  simp [height,form_old,old,Site.height_galois]

lemma over_old {p : Site} : p.apple.Over F ↔ ∀ σ, (p.galois σ).Over F := by
  simp [Over,form_old,old]

@[simp] lemma over_site {p : Site} {K : GField} : p.apple.Over K ↔ p.Over K := by
  rw [over_old]
  refine ⟨fun h => ?_,fun h σ => ?_⟩
  · simpa [Site.galois_one] using h 1
  rw [Site.Over, Site.num_galois, ← h.emb_num', ← K.emb_proj]
  exact LField.emb_mem_subfield ..

@[simp] lemma over_origin : origin.Over F := over_old.mpr fun _ => Site.over_origin
@[simp] lemma over_infinity : infinity.Over F := over_old.mpr fun _ => Site.over_infinity

lemma above (h : ∀ σ : AbsGal ℚ, (galois σ P).Present) :
    ∃ F, P.Over F := by
  let S := Set.range (galois · P)
  have : Finite S := (finite_conjugates P).to_subtype
  have ex (Q : S) : ∃ F, Q.val.form.over F :=
    Q.val.ok.above (by obtain ⟨_,σ,rfl⟩ := Q; exact h _)
  choose F hf using ex
  obtain ⟨E,he⟩ := (Set.finite_range F).bddAbove
  exact ⟨E,fun σ => ((ok _).mono (hf ⟨_,σ,rfl⟩) (he (Set.mem_range_self _))).1⟩

def det' (F : LField) (P Q : Apple) : 𝓞 F :=
  P.num' F * Q.den' F - Q.num' F * P.den' F

lemma Line.det {a b c d : A} (h : P.Line a b) (k : Q.Line c d)
    (z : a = 0 → b ≠ 0) (w : c = 0 → d ≠ 0) :
    b * c - d * a = 0 ↔ P = Q := by
  rcases P with ⟨_|x⟩ <;> rcases Q with ⟨_|y⟩ <;> simp [Line] at h k ⊢
  · simp [h,k]
  · have hc : c ≠ 0 := fun e => w e (by rw [k,e,zero_mul])
    simpa [h] using mul_ne_zero (z h) hc
  · have ha : a ≠ 0 := fun e => z e (by rw [h,e,zero_mul])
    simpa [k] using mul_ne_zero (w k) ha
  · have ha : a ≠ 0 := fun e => z e (by rw [h,e,zero_mul])
    have hc : c ≠ 0 := fun e => w e (by rw [k,e,zero_mul])
    rw [h,k, show _ - _ = a*c*(x-y) by ring]
    simp [ha,hc,sub_eq_zero]

lemma Over.nz (hp : P.Over F) :
    κ F (P.den' F) = 0 → κ F (P.num' F) ≠ 0 := by
  rw [map_eq_zero_iff _ (κ_inj F), Ne, map_eq_zero_iff _ (κ_inj F), den', num']
  intro z w
  have eq := Matrix.ext_iff.mpr hp.inv 0 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,z,w] at eq

lemma Over.det'_eq_zero (hp : P.Over F) (hq : Q.Over F) : P.det' F Q = 0 ↔ P = Q := by
  rw [← map_eq_zero_iff _ (κ_inj F), det',map_sub,map_mul,map_mul]
  exact hp.line.det hq.line hp.nz hq.nz

variable (v : FinPlace F)
def dist (P Q : Apple) : ℝ := v.toPlace.abv (P.det' F Q)

def contact (P Q : Apple) : ℝ := -Real.log (dist v P Q)

lemma dist_nonneg (P Q : Apple) : 0 ≤ dist v P Q := v.toPlace.abv.nonneg _
lemma dist_le_one (P Q : Apple) : dist v P Q ≤ 1 := v.abv_int_le_one _
@[simp] lemma contact_self (P : Apple) : contact v P P = 0 := by
  simp [contact,dist,det']

lemma Over.dist_pos (hp : P.Over F) (hq : Q.Over F) (n : P ≠ Q) : 0 < dist v P Q :=
  v.toPlace.abv.pos (by simpa using mt (hp.det'_eq_zero hq).mp n)

@[simp] lemma det'_site (p q : Site) : p.apple.det' F q.apple = p.det' F q := by
  simp [det',Site.det']

@[simp] lemma dist_site (p q : Site) : dist v p.apple q.apple = Site.dist v p q := by
  rw [dist,det'_site]; rfl

@[simp] lemma contact_site (p q : Site) : contact v p.apple q.apple = Site.contact v p q := by
  rw [contact,dist_site]; rfl


def zinv (F : LField) (P : Apple) := (P.dual F).det

lemma Over.unit_zinv (h : P.Over F) : IsUnit (P.zinv F) := by
  apply IsUnit.of_mul_eq_one (P.basis F).det
  rw [mul_comm,zinv,← Matrix.det_mul,h.inv,Matrix.det_one]

private lemma trans_id (B C D : M (𝓞 F)) (h : C * D = 1) :
    (B * D) 0 1 = (B 0 1 * C 0 0 - C 0 1 * B 0 0) * D.det := by
  have h₁ := Matrix.ext_iff.mpr h 0 0
  have h₂ := Matrix.ext_iff.mpr h 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at *
  linear_combination
    -(B 0 0 * D 0 1 + B 0 1 * D 1 1) * h₁ + (B 0 0 * D 0 0 + B 0 1 * D 1 0) * h₂

lemma transition (P : Apple) (h : Q.Over F) :
    (P.basis F * Q.dual F) 0 1 = P.det' F Q * Q.zinv F :=
  trans_id _ _ _ h.inv


lemma Line.cross {a b c d : A} (h : P.Line a b) (k : P.Line c d) : b * c = d * a := by
  rcases P with ⟨_|x⟩ <;> simp [Line] at h k
  · rw [h,k]; simp
  rw [h,k]; ring

lemma Over.coprime (hp : P.Over F) : IsCoprime (P.den' F) (P.num' F) := by
  refine ⟨P.dual F 0 0, P.dual F 1 0, ?_⟩
  rw [mul_comm,mul_comm _ (P.num' F)]
  simpa [den',num',Matrix.mul_apply,Fin.sum_univ_two] using Matrix.ext_iff.mpr hp.inv 0 0

lemma Over.factor (hp : P.Over F)
    {a b : 𝓞 F} (l : P.Line (κ F a) (κ F b)) (h : IsCoprime a b) :
    ∃ u, IsUnit u ∧ P.den' F = u * a ∧ P.num' F = u * b := by
  have e : P.num' F * a = b * P.den' F := κ_inj _ (by
    rw [map_mul,map_mul]; exact hp.line.cross l)
  obtain ⟨c,d,z⟩ := h
  let u := c * P.den' F + d * P.num' F
  have e1 : P.den' F = u * a := by
    unfold u; linear_combination -(P.den' F) * z - d * e
  have e2 : P.num' F = u * b := by
    unfold u; linear_combination -(P.num' F) * z + c * e
  exact ⟨u, hp.coprime.isUnit_of_dvd' (dvd_of_mul_right_eq _ e1.symm)
    (dvd_of_mul_right_eq _ e2.symm), e1,e2⟩

lemma Line.gal {a b : A} (l : P.Line a b) (σ : AbsGal ℚ) :
    (galois σ P).Line (σ a) (σ b) := by
  rcases P with ⟨_|x⟩ <;> simp [galois,Line] at *
  · exact l
  · rw [l,map_mul]

variable {K : GField} (σ : AbsGal ℚ)

abbrev liftGal := RingOfIntegers.mapRingHom (K.proj σ).toAlgHom.toRingHom

lemma κ_gal (x : 𝓞 K) : κ K (liftGal σ x) = σ (κ K x) :=
  K.emb_proj σ _

lemma Over.factor_gal (hp : P.Over K) :
    ∃ u : 𝓞 K, IsUnit u ∧
      (galois σ P).den' K = u * liftGal σ (P.den' K) ∧
      (galois σ P).num' K = u * liftGal σ (P.num' K) := by
  refine (hp.gal σ).factor ?_ (hp.coprime.map _)
  rw [κ_gal,κ_gal]; exact hp.line.gal σ

lemma Over.det_gal (hp : P.Over K) (hq : Q.Over K) :
    ∃ u : 𝓞 K, IsUnit u ∧ (galois σ P).det' K (galois σ Q) =
      u * liftGal σ (P.det' K Q) := by
  obtain ⟨x,hx,dx,nx⟩ := hp.factor_gal σ
  obtain ⟨y,hy,dy,ny⟩ := hq.factor_gal σ
  refine ⟨x*y,hx.mul hy,?_⟩
  rw [det',det',dx,nx,dy,ny,map_sub,map_mul,map_mul]
  ring

lemma Over.gal_eq (hp : P.Over K) {σ τ : AbsGal ℚ} (e : K.proj σ = K.proj τ) :
    galois σ P = galois τ P := by
  apply ((hp.gal σ).det'_eq_zero (hp.gal τ)).mp
  obtain ⟨_,_,dx,nx⟩ := hp.factor_gal σ
  obtain ⟨_,_,dy,ny⟩ := hp.factor_gal τ
  rw [det',dx,nx,dy,ny,liftGal,liftGal,e]
  ring

end Apple
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
