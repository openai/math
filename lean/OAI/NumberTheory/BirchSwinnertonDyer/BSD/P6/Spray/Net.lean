module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tuple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Simplex.CohomSimplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom

/-!
# Net: the tuple cochain complex

For a map `p : Y → X`, form the cochains with values in A. In degree n,
these are functions of (n+1)-tuples in the fibers, invariant on path components
of tuple space. The differential is alternating via faces.
We do not require p to be continuous.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

/-- Constant along paths. -/
def Steady {T A : Type} [TopologicalSpace T] (f : T → A) : Prop :=
  ∀ ⦃x y⦄, Joined x y → f x = f y

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {p : Y → X} {A : Type} [CommRing A]

namespace Net

/-- Alternating omission for the tuples simplicial structure. -/
def delta {n} (f : Tuple p n → A) (t : Tuple p (n+1)) : A :=
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f (t.sub i.succAbove)

section
omit [TopologicalSpace X] [TopologicalSpace Y]

lemma delta_over {n} (f : Tuple p n → A) (x v) :
    delta f (.over x v) = Common.Simplex.δ (fun w => f (.over x w)) v := rfl

@[simp] lemma delta_zero {n} : delta (0 : Tuple p n → A) = 0 := by
  ext; simp [delta]


@[simp] lemma delta_add {n} (f g : Tuple p n → A) :
    delta (f+g) = delta f + delta g := by
  ext; simp [delta,smul_add,Finset.sum_add_distrib]

@[simp] lemma delta_smul {n} (a : A) (f : Tuple p n → A) :
    delta (a • f) = a • delta f := by
  ext
  simp only [delta,Pi.smul_apply,Finset.smul_sum]
  simp_rw [smul_comm _ a]

@[simp] lemma delta_delta {n} (f : Tuple p n → A) :
    delta (delta f) = 0 := by
  ext t
  cases t using Arrayed.over_cases
  rw [delta_over]
  simp_rw [delta_over,Common.Simplex.δ_sq]; rfl

end

lemma steady_delta {n} {f : Tuple p n → A} (hf : Steady f) :
    Steady (delta f) := by
  intro t t' h
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hf (h.map (Arrayed.continuous_sub _)))

/-- Group of cochains as submodule of raw data. -/
def data (p : Y → X) (A : Type) [CommRing A] :
    Submodule A (∀ n, Tuple p n → A) where
  carrier := {f | (∀ n, Steady (f n)) ∧ ∃ N, ∀ n ≥ N, f n = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl,0,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,N,h⟩ ⟨hg,M,k⟩
    exact ⟨fun n _ _ e => congrArg₂ _ (hf n e) (hg n e),max N M,
      fun n hn => by rw [Pi.add_apply,h n (by omega),k n (by omega),add_zero]⟩
  smul_mem' := by
    rintro a f ⟨hf,N,h⟩
    exact ⟨fun n _ _ e => congrArg (a • ·) (hf n e),N,fun n hn => by
      rw [Pi.smul_apply,h n hn,smul_zero]⟩


def rawD (c : ∀ n, Tuple p n → A) : ∀ n, Tuple p n → A
  | 0 => 0
  | n+1 => delta (c n)

def dataD : data p A →+ data p A where
  toFun c := ⟨rawD c.1, by
    rcases c.2 with ⟨h,N,k⟩
    refine ⟨?_,N+1,?_⟩
    · rintro (_|n)
      · exact fun _ _ _ => rfl
      · exact steady_delta (h _)
    · rintro (_|n) hn
      · omega
      · rw [rawD,k n (by omega),delta_zero]⟩
  map_zero' := Subtype.ext (funext fun n => by
    change rawD _ n = _
    cases n
    · rfl
    · exact delta_zero)
  map_add' c d := Subtype.ext (funext fun n => by
    cases n
    · exact (add_zero 0).symm
    · exact delta_add _ _)


def dataPart (i : ℤ) : data p A →+ data p A where
  toFun c := ⟨fun n => if i=n then c.1 n else 0, by
    rcases c.2 with ⟨h,N,k⟩
    refine ⟨fun n => ?_,N,fun n hn => ?_⟩
    · dsimp only; split; exact h n; exact fun _ _ _ => rfl
    · dsimp only; split; exact k n hn; exact rfl⟩
  map_zero' := Subtype.ext (funext fun n => show (if i=n then 0 else (0 : Tuple p n → A)) = 0 from ite_self _)
  map_add' c d := Subtype.ext (funext fun n => by
    change (if i=n then c.1 n+d.1 n else 0) =
      (if i=n then c.1 n else 0) + if i=n then d.1 n else 0
    split; exact rfl; exact (add_zero _).symm)

lemma dataPart_val (i : ℤ) (c : data p A) n :
    (dataPart i c).1 n = if i=n then c.1 n else 0 := rfl

end Net

open Net in
/-- Čech complex, all tuple lengths, path-invariant. -/
def Net (p : Y → X) (A : Type) [CommRing A] : DG where
  carrier := data p A
  d := dataD
  part := dataPart
  d_d c := Subtype.ext (funext fun n => by
    match n with
    | 0 => rfl
    | 1 => exact delta_zero
    | _+2 => exact delta_delta _)
  part_d i c := Subtype.ext (funext fun n => by
    rw [dataPart_val]
    cases n with
    | zero => split <;> rfl
    | succ n =>
      change _ = delta ((dataPart (i-1) c).1 n)
      simp only [dataPart_val, show (i-1=(n:ℤ)) ↔ (i=(n+1:ℕ)) by omega]
      split
      · rfl
      · rw [delta_zero])
  part_part i j c := Subtype.ext (funext fun n => by
    rw [dataPart_val,dataPart_val]
    by_cases h : i = j
    · subst j; simp +contextual [dataPart_val]
    · rw [_root_.ite_eq_right h]
      split
      · rw [_root_.ite_eq_right (by omega)]
        rfl
      · rfl)
  sum_part c := by
    obtain ⟨N,h⟩ := c.2.2
    refine ⟨Finset.Ico 0 (N:ℤ),Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    funext n
    simp [Finset.sum_apply,dataPart_val]
    exact fun hn => (h n hn).symm

namespace Net

instance : Module A (Net p A) := (inferInstance : Module A (data p A))

/-- Read cochain value. -/
def val (c : Net p A) (n : ℕ) : Tuple p n → A := c.1 n

@[ext]
lemma ext {c d : Net p A} (h : ∀ n t, val c n t = val d n t) : c = d :=
  Subtype.ext (funext fun n => funext (h n))

variable (c d : Net p A)

lemma steady (n : ℕ) : Steady (val c n) := c.2.1 n


section
variable (n : ℕ) (t : Tuple p n)

@[simp] lemma val_zero : val (0 : Net p A) n t = 0 := rfl
@[simp] lemma val_add : val (c+d) n t = val c n t + val d n t := rfl
@[simp] lemma val_sub : val (c-d) n t = val c n t - val d n t := rfl
@[simp] lemma val_neg : val (-c) n t = -val c n t := rfl
@[simp] lemma val_nsmul (m : ℕ) : val (m • c) n t = m • val c n t := rfl
@[simp] lemma val_zsmul (m : ℤ) : val (m • c) n t = m • val c n t := rfl
@[simp] lemma val_smul (a : A) : val (a • c) n t = a • val c n t := rfl

/-- Evaluation as linear map on cochains. -/
def ev : Net p A →ₗ[A] A where
  toFun c := val c n t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma ev_apply : ev n t c = val c n t := rfl

@[simp] lemma val_tw (i : ℤ) : val (tw i c) n t = tw i (val c n t) :=
  map_tw (ev n t) _ _

lemma val_sum {I : Type*} (s : Finset I) (f : I → Net p A) :
    val (∑ i ∈ s, f i) n t = ∑ i ∈ s, val (f i) n t :=
  map_sum (ev n t) _ _

lemma val_part (i : ℤ) : val ((Net p A).part i c) n t = if i=n then val c n t else 0 :=
  ite_apply _ _ _ _

end

@[simp] lemma val_part_self (n : ℕ) (t) :
    val ((Net p A).part n c) n t = val c n t := by rw [val_part, _root_.ite_eq_left rfl]

@[simp] lemma val_odd (n : ℕ) (t) :
    val ((Net p A).odd c) n t = tw n (val c n t) := by
  rw [← val_part_self, DG.part_odd,val_tw,val_part_self]

lemma val_d_zero : val ((Net p A).d c) 0 = 0 := rfl
@[simp] lemma val_d_zero_apply (t) : val ((Net p A).d c) 0 t = 0 := rfl

lemma val_d_delta (n) : val ((Net p A).d c) (n+1) = delta (val c n) := rfl

lemma val_d_succ (n : ℕ) (t : Tuple p (n+1)) :
    val ((Net p A).d c) (n+1) t =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • val c n (t.sub i.succAbove) := rfl

instance : (Net p A).Linear A where
  d_smul a c := by
    apply ext; intro n
    cases n
    · intro; simp
    · exact congrFun (delta_smul a (val c _))
  part_smul i a c := by
    apply ext; intro n t
    rw [val_part,val_smul,val_smul,val_part]
    split
    · rfl
    · rw [smul_zero]

variable {c d}

lemma deg_iff (i : ℤ) :
    (Net p A).Deg i c ↔ ∀ n : ℕ, i ≠ n → ∀ t, val c n t = 0 := by
  constructor
  · intro h n e t
    rw [← h.eq,val_part,_root_.ite_eq_right e]
  · intro h
    apply ext; intro n t
    rw [val_part]; split
    · exact rfl
    · exact (h n ‹_› _).symm

lemma ext_int {i : ℤ} (hc : (Net p A).Deg i c) (hd : (Net p A).Deg i d)
    (h : ∀ n : ℕ, i = n → ∀ t, val c n t = val d n t) : c = d := by
  refine ext fun n t => ?_
  by_cases e : i = n
  · exact h _ e _
  rw [(deg_iff i).mp hc n e, (deg_iff i).mp hd n e]

lemma ext_deg (n : ℕ) (hc : (Net p A).Deg n c) (hd : (Net p A).Deg n d)
    (h : ∀ t, val c n t = val d n t) : c = d := by
  apply ext_int hc hd
  intro m e
  obtain rfl : n = m := by omega
  exact h

lemma ge_zero : (Net p A).GE 0 := by
  intro i hi c hc
  exact ext_int hc (DG.deg_zero ..) (by intro n e; omega)

@[elab_as_elim]
lemma induction {motive : Net p A → Prop} (c : Net p A)
    (deg : ∀ (n : ℕ) (c), (Net p A).Deg n c → motive c)
    (add : ∀ c d, motive c → motive d → motive (c+d)) : motive c := by
  refine DG.induction c ?_ add
  intro i c h
  by_cases hi : i < 0
  · rw [ge_zero hi h]
    exact deg 0 _ (DG.deg_zero ..)
  · exact deg i.toNat _ (h.cast (by omega))


/-- Cochain via its family of values. -/
def of (f : ∀ n, Tuple p n → A) (hf : ∀ n, Steady (f n))
    (hb : ∃ N, ∀ n ≥ N, ∀ t, f n t = 0) : Net p A :=
  ⟨f, hf, hb.imp fun _ h n hn => funext (h n hn)⟩

@[simp] lemma val_of (f : ∀ n, Tuple p n → A) (hf hb n t) :
    val (of f hf hb) n t = f n t := rfl

lemma bound (c : Net p A) : ∃ N, ∀ n ≥ N, ∀ t, val c n t = 0 :=
  c.2.2.imp fun _ h n hn => congrFun (h n hn)

/-- Cochain supported in a single degree. -/
def single (n : ℕ) (f : Tuple p n → A) (hf : Steady f) : Net p A :=
  of (Pi.single n f) (by
    intro m
    by_cases h : m = n
    · subst m; simpa
    · rw [Pi.single_eq_of_ne h]; exact fun _ _ _ => rfl)
    ⟨n+1, fun m hm => by rw [Pi.single_eq_of_ne (by omega)]; exact fun _ => rfl⟩

lemma deg_single (n : ℕ) (f : Tuple p n → A) (hf) :
    (Net p A).Deg n (single n f hf) :=
  (deg_iff _).mpr fun m h => congrFun (Pi.single_eq_of_ne (by omega) _)

lemma val_single (n : ℕ) (f : Tuple p n → A) (hf) :
    val (single n f hf) n = f :=
  Pi.single_eq_same ..

@[simp] lemma val_single_apply (n : ℕ) (f : Tuple p n → A) (hf t) :
    val (single n f hf) n t = f t := by rw [val_single]

lemma single_val (c : Net p A) (n : ℕ) :
    single n (val c n) (steady c n) = (Net p A).part n c :=
  ext_deg n (deg_single ..) (DG.deg_part ..) (fun _ => by simp)

lemma d_single (n : ℕ) (f : Tuple p n → A) (hf) :
    (Net p A).d (single n f hf) = single (n+1) (delta f) (steady_delta hf) := by
  apply ext_deg (n+1) ((deg_single ..).d.cast (by omega)) (deg_single ..)
  intro t
  rw [val_d_delta,val_single,val_single]

lemma cycle_iff_deg (n : ℕ) (hc : (Net p A).Deg n c) :
    (Net p A).Cycle c ↔ ∀ t, delta (val c n) t = 0 := by
  rw [← val_d_delta]
  exact ⟨fun h _ => by rw [h.eq,val_zero],
    ext_deg (n+1) (hc.d.cast (by omega)) (DG.deg_zero ..)⟩

lemma cycle_iff : (Net p A).Cycle c ↔ ∀ n t, delta (val c n) t = 0 := by
  simp_rw [← val_d_delta]
  refine ⟨fun h n t => by rw [h.eq,val_zero],fun h => ext ?_⟩
  rintro (_|n)
  · exact fun _ => rfl
  · exact h n

end Net
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
