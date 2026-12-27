module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion

/-! # Correctness of the local computation -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local
open Algebraic Codes BSD Common

variable {M : Data} {p : FPlace ℚ} {s d m : ℕ} {A : AV ℚ}
  (D : M.Display A.spec) (r : Reading p s)

def Has (x : Point) (a : Pts A) : Prop :=
  D.coords a (decode M r x)

def Holds (ys : Table) (y : Fin d → Pts A) : Prop :=
  ∀ i : Fin d, Has D r (atRow ys i.val) (y i)

lemma ok_iff (ys : Table) :
    OK M s d ys ↔ ∃ y : Fin d → Pts A, Holds D r ys y := by
  simp only [OK, AllFin, good_iff M r, ← D.exists_coords, Classical.skolem]
  rfl

lemma origin : Has D r (base M s) 0 := by
  rw [Has, decode_base]; exact D.zero

variable {D r} {x x' : Point} {a b : Pts A}

namespace Has

lemma eq (hx : Has D r x a) (hy : Has D r x' b) :
    align M s x x' ↔ a = b :=
  (align_iff M r ..).trans (D.same hx hy)

lemma smul (hx : Has D r x a) (n : ℕ) : Has D r (multiple M s x n) (n • a) := by
  rw [Has, decode_multiple]; exact D.coords_multiple hx n

lemma add (hx : Has D r x a) (hy : Has D r x' b) : Has D r (Codes.add M s x x') (a+b) := by
  rw [Has, decode_add]; exact D.coords_plus hx hy

lemma action (hx : Has D r x a) {i : ℕ} (σ : GalAbs ℚ)
    (h : ∀ e, r.read (act s i e) = σ (r.read e)) :
    Has D r (actionOn M s i x) (σ • a) := by
  simp only [Has, actionOn, decode_tuple, h]
  exact D.natural σ.toAlgHom.toRingHom (by ext q; exact σ.commutes q) hx

lemma fixed_iff (hx : Has D r x a) : fixed M s x ↔ Fixed p a := by
  constructor
  · intro h σ hσ
    obtain ⟨i,hi,e⟩ := r.inertia_full σ hσ
    exact ((hx.action σ e).eq hx).mp (h i hi)
  · intro h i hi
    obtain ⟨σ,hσ,e⟩ := r.inertia_sound i hi
    exact ((hx.action σ e).eq hx).mpr (h σ hσ)

lemma action_geo (hx : Has D r x a) (hf : Fixed p a) :
    Has D r (actionOn M s (geo s) x) (p.arithFrob⁻¹ • a) := by
  obtain ⟨σ,hσ,e⟩ := r.geo_sound
  have h := hx.action (i := geo s) (p.arithFrob⁻¹ * σ) e
  rwa [mul_smul, hf σ hσ] at h
end Has

variable {ys : Table} {y : Fin d → Pts A}

lemma Holds.combo (h : Holds D r ys y) (c : ℕ → ℕ) :
    Has D r (combo M s d ys c) (∑ i : Fin d, c i.val • y i) := by
  unfold Local.combo
  induction d with
  | zero => simp [origin]
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, Fin.sum_univ_castSucc]
    exact (ih (y := fun i => y i.castSucc) (fun i => h i.castSucc)).add ((h (Fin.last d)).smul _)

abbrev Listing (M : Data) (A : AV ℚ) (m : ℕ) :=
  Fin (size M m) ≃ ntors (Pts A) (m*m)

lemma listing (hm : m ≠ 0) (hg : M.g = A.dim) : Nonempty (Listing M A m) := by
  have : NeZero ((m*m:ℕ) : AlgebraicClosure ℚ) :=
    ⟨by exact_mod_cast mul_ne_zero hm hm⟩
  have hc : Nat.card (ntors (Pts A) (m*m)) = size M m := by
    rw [size, hg]; exact A.card_ntors _ _
  have := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (mul_ne_zero hm hm))
  exact Finite.card_eq.mp (by rw [Nat.card_fin, hc])

lemma table_iff (D : M.Display A.spec) (r : Reading p s)
    (hm : m ≠ 0) (hg : M.g = A.dim) (xs : Table) :
    OK M s (size M m) xs ∧ complete M s m xs ↔
      ∃ e : Listing M A m, Holds D r xs (fun i => (e i).val) := by
  rw [ok_iff D r]
  constructor
  · rintro ⟨⟨u,h⟩,zero,sep⟩
    let f : Fin (size M m) → ntors (Pts A) (m*m) := fun i =>
      ⟨u i, ntors.mem_iff.mpr ((((h i).smul _).eq (origin D r)).mp (zero i))⟩
    have hf : Function.Injective f := fun i j e =>
      Fin.ext (sep i j (((h i).eq (h j)).mpr (congrArg Subtype.val e)))
    exact ⟨Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective_of_equiv
      (listing hm hg).some).mp hf⟩, h⟩
  · rintro ⟨e,h⟩
    exact ⟨⟨_,h⟩,
      fun i => (((h i).smul _).eq (origin D r)).mpr (ntors.mem_iff.mp (e i).prop),
      fun i j a => congrArg Fin.val (e.injective (Subtype.ext (((h i).eq (h j)).mp a)))⟩

variable {e : Listing M A m} {xs : Table} (tab : Holds D r xs (fun i => (e i).val))

include tab in
lemma layer_iff (hx : Has D r x a) : layer M s m xs x ↔ Layer p m a := by
  constructor
  · rintro ⟨i,hf,he⟩
    exact ⟨_, ntors.mem_iff.mp (e i).prop, (tab i).fixed_iff.mp hf,
      (((tab i).smul _).eq hx).mp he⟩
  · rintro ⟨z,hz,hf,rfl⟩
    obtain ⟨i,he⟩ := e.surjective ⟨z,ntors.mem_iff.mpr hz⟩
    have hi := tab i
    simp only [he] at hi
    exact ⟨i,hi.fixed_iff.mpr hf, ((hi.smul _).eq hx).mpr rfl⟩

lemma digit_lt (k : Fin (m^d)) (i : Fin d) : digit m k i < m :=
  (finFunctionFinEquiv.symm k i).isLt

lemma digits (c : Fin d → ℕ) (hc : ∀ i, c i < m) :
    ∃ k : Fin (m^d), c = fun i : Fin d => digit m k i := by
  obtain ⟨k,h⟩ := finFunctionFinEquiv.symm.surjective (fun i => ⟨c i, hc i⟩)
  exact ⟨k, funext fun i => congrArg Fin.val (congrFun h i).symm⟩

include tab in
lemma columns_iff (h : Holds D r ys y) (F : Grid) :
    columns M s m d xs ys F ↔ Readout p m y (matrix d F) := by
  constructor
  · rintro ⟨lay,span,ind,fr⟩
    have l (j) := (layer_iff tab (h j)).mp (lay j)
    refine ⟨l, ?_, ?_, fun j =>
      (((h j).action_geo (l j).fixed).eq (h.combo _)).mp (fr j)⟩
    · rintro _ ⟨z,hz,hf,rfl⟩
      obtain ⟨i,he⟩ := e.surjective ⟨z,ntors.mem_iff.mpr hz⟩
      have hi := tab i
      simp only [he] at hi
      obtain ⟨k,hk⟩ := span i (hi.fixed_iff.mpr hf)
      exact ⟨_,digit_lt k, ((hi.smul _).eq (h.combo (digit m k))).mp hk⟩
    · intro c hc
      obtain ⟨k,rfl⟩ := digits c hc
      intro z
      exact ind k (((h.combo _).eq (origin D r)).mpr z)
  · intro R
    refine ⟨fun j => (layer_iff tab (h j)).mpr (R.layer j), ?_, ?_, fun j =>
      (((h j).action_geo (R.layer j).fixed).eq (h.combo _)).mpr (R.frob j)⟩
    · intro i hf
      obtain ⟨c,hc,hz⟩ := R.spans _
        ⟨_,ntors.mem_iff.mp (e i).prop, (tab i).fixed_iff.mp hf, rfl⟩
      obtain ⟨k,rfl⟩ := digits c hc
      exact ⟨k,(((tab i).smul _).eq (h.combo _)).mpr hz⟩
    · intro k hz
      exact R.indep _ (digit_lt k) (((h.combo _).eq (origin D r)).mp hz)

lemma holds_two (D : M.Display A.spec) (p : FPlace ℚ)
    (x : Fin m → Pts A) (y : Fin d → Pts A) :
    ∃ s, valid p.q s ∧ ∃ r : Reading p s, ∃ xs ys, Holds D r xs x ∧ Holds D r ys y := by
  choose z hz using fun i => D.exists_local (Sum.elim x y i)
  obtain ⟨s,hs,r,hr⟩ := cover_family M p z
  choose f hf using hr
  refine ⟨s, hs, r, List.ofFn (fun i => f (.inl i)), List.ofFn (fun i => f (.inr i)),
    fun i => ?_, fun j => ?_⟩
  · simpa [Has, atRow, hf] using hz (.inl i)
  · simpa [Has, atRow, hf] using hz (.inr j)

lemma matrix_surj (d) : Function.Surjective (matrix d) := fun f =>
  ⟨List.ofFn (fun i => List.ofFn (f i)), funext fun _ => funext fun _ => by simp [matrix, entry]⟩

public theorem test_iff (ha : M.Displays A.spec ∧ M.g = A.dim) {zs k} :
    test (M,p.q,zs,k) ↔ Result A p zs k := by
  obtain ⟨⟨D⟩,hg⟩ := ha
  have hm : aux p.q ^ k ≠ 0 := pow_ne_zero _ (prime_aux _).ne_zero
  constructor
  · rintro ⟨s,hs,d,xs,ys,F,⟨v,a,w,b⟩,hz⟩
    obtain ⟨r⟩ := sound p s hs
    obtain ⟨e,t⟩ := (table_iff D r hm hg xs).mp ⟨v,w⟩
    obtain ⟨y,u⟩ := (ok_iff D r ys).mp a
    exact ⟨d,y,_,(columns_iff t u F).mp b,hz⟩
  · rintro ⟨d,y,F,R,hz⟩
    obtain ⟨e⟩ := listing hm hg
    obtain ⟨F,rfl⟩ := matrix_surj d F
    obtain ⟨s,hs,r,xs,ys,t,u⟩ := holds_two D p (fun i => (e i).val) y
    obtain ⟨v,w⟩ := (table_iff D r hm hg xs).mpr ⟨_,t⟩
    exact ⟨s,hs,d,xs,ys,F,⟨v, (ok_iff D r ys).mpr ⟨_,u⟩, w, (columns_iff t u F).mpr R⟩, hz⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Local
