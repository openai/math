module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Bnd
public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Zone
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

/-! Weighted sums on independent zones. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace Load

variable {c d : Load}

theorem Sub.split (h : d.Sub c) : ∃ e : Load, Disjoint d.s e.s ∧ c = d + e := by
  let e : Load := {
    s := c.s \ d.s
    w := fun j => if j ∈ d.s then 0 else c.w j
    pos := by
      intro j hj
      obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hj
      rw [ite_eq_right n]
      exact c.pos m
    null := by
      intro j hj
      split
      · rfl
      · exact c.null (fun m => hj (Finset.mem_sdiff.mpr ⟨m, by assumption⟩))
  }
  refine ⟨e, Finset.disjoint_sdiff, ?_⟩
  ext j
  simp only [add_w, e]
  split
  · rw [h.eq (by assumption), add_zero]
  · rw [d.null (by assumption), zero_add]

theorem split_one {j : ℕ} (hj : j ∈ c.s) :
    ∃ d e : Load, d.s = {j} ∧ Disjoint d.s e.s ∧ c = d + e := by
  let d : Load := {
    s := {j}
    w := fun i => if i = j then c.w j else 0
    pos := by simpa using c.pos hj
    null := by intro i hi; exact ite_eq_right (by simpa using hi)
  }
  obtain ⟨e, h⟩ := Sub.split (show d.Sub c from ⟨by simpa [d], by simp [d]⟩)
  exact ⟨d,e,rfl,h⟩

theorem v_single (c : Load) {j} (eq : c.s = {j}) : c.v = c.w j ^ 2 := by simp [v, eq]

theorem mem_single {c : Load} {j} (eq : c.s = {j}) : j ∈ c.s := by simp [eq]

theorem fold_ind {p : Load → Prop} (zero : p 0)
    (cons : ∀ (c d : Load) (j : ℕ), c.s = {j} → Disjoint c.s d.s → p d → p (c + d))
    (c : Load) : p c := by
  induction hc : c.s.card using Nat.strong_induction_on generalizing c with
  | h n ih =>
    rcases c.s.eq_empty_or_nonempty with eq | ⟨j, hj⟩
    · have z : c = 0 := by ext; rw [c.null (by simp [eq]), zero_w]
      exact z ▸ zero
    · obtain ⟨a, d, eq, dj, rfl⟩ := split_one hj
      rw [add_s, Finset.card_union_of_disjoint dj, eq, Finset.card_singleton] at hc
      exact cons a d j eq dj (ih _ (by omega) d rfl)

theorem meld_ind {p : Load → Prop} (zero : p 0)
    (single : ∀ (c : Load) (j : ℕ), c.s = {j} → p c)
    (add : ∀ (c d : Load), Disjoint c.s d.s → p c → p d → p (c + d))
    (c : Load) : p c :=
  fold_ind zero (fun c d j h dj => add c d dj (single c j h)) c

end Load

variable {M : Type*} [RankLat M]

def fold (a : ℕ → F M) (l : List ℕ) : F M :=
  l.foldr (fun j => cadd (a j)) 0

def meld (c : Load) (x : ℕ → F M) : F M :=
  fold (fun j => dil (c.w j) (x j)) c.s.toList

variable {l l' : List ℕ} {j : ℕ} {a x : ℕ → F M}
  {S : BlockSystem M} {U : Set ℕ} {c d : Load}

theorem fold_on (h : ∀ j ∈ l, S.On U (a j)) : S.On U (fold a l) := by
  induction l with
  | nil => exact S.on_zero U
  | cons j l ih => exact (h j (by simp)).cadd (ih (fun _ hj => h _ (.tail _ hj)))

def Local (S : BlockSystem M) (a : ℕ → F M) : Prop := ∀ j, S.On (zone {j}) (a j)

theorem Local.fold_perm (h : Local S a) (p : l.Perm l') (n : l.Nodup) :
    fold a l = fold a l' := by
  induction p with
  | nil => rfl
  | cons j _ ih => exact congrArg (cadd (a j)) (ih (List.nodup_cons.mp n).2)
  | trans p _ ih ih' => exact (ih n).trans (ih' (p.nodup n))
  | swap i j l =>
    change cadd (a j) (cadd (a i) (fold a l)) = _
    have dj : Disjoint (zone {i,j}) (zone {k | k ∈ l}) := by
      apply zone_disj
      simp only [List.nodup_cons, List.mem_cons, not_or] at n
      simp [n]
    have on : S.On (zone {k | k ∈ l}) (fold a l) :=
      fold_on (fun k hk => (h k).mono (zone_mono (Set.singleton_subset_iff.mpr hk)))
    have u : S.On (zone {i,j}) (a i) := (h i).mono (zone_mono (by simp))
    have v : S.On (zone {i,j}) (a j) := (h j).mono (zone_mono (by simp))
    rw [← (S.rotates dj v u on).assoc, cadd_comm (a j) (a i), (S.rotates dj u v on).assoc]
    rfl

theorem fold_append {V : Set ℕ} (dj : Disjoint U V)
    (h : ∀ j ∈ l, S.On U (a j)) (k : S.On V (fold a l')) :
    fold a (l ++ l') = cadd (fold a l) (fold a l') := by
  induction l with
  | nil => exact (zero_cadd _).symm
  | cons j l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    change cadd (a j) (fold a (l ++ l')) = _
    rw [ih h.2, ← (S.rotates dj h.1 (fold_on h.2) k).assoc]
    rfl

theorem fold_congr (h : ∀ j ∈ l, a j = x j) : fold a l = fold x l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact congrArg₂ cadd h.1 (ih h.2)

theorem meld_zero (x : ℕ → F M) : meld 0 x = 0 := by simp [meld, fold]

theorem meld_single (x : ℕ → F M) (eq : c.s = {j}) :
    meld c x = dil (c.w j) (x j) := by simp [meld, eq, fold]

theorem meld_on (h : ∀ j ∈ c.s, S.On U (x j)) : S.On U (meld c x) :=
  fold_on (fun j hj => (h j (Finset.mem_toList.mp hj)).dil _)

theorem Local.on (h : Local S x) {s : Finset ℕ} (hj : j ∈ s) :
    S.On (zone s) (x j) :=
  (h j).mono (zone_mono (Set.singleton_subset_iff.mpr hj))

theorem Local.meld_on (h : Local S x) (c : Load) : S.On (zone c.s) (meld c x) :=
  Crash.meld_on (fun _ => h.on)

theorem subfold (x : ℕ → F M) (sub : c.Sub d) :
    fold (fun j => dil (d.w j) (x j)) c.s.toList = meld c x :=
  fold_congr (fun j hj => by rw [sub.eq (Finset.mem_toList.mp hj)])

theorem Local.meld_add (h : Local S x) (dj : Disjoint c.s d.s) :
    meld (c+d) x = cadd (meld c x) (meld d x) := by
  have p : (c+d).s.toList.Perm (c.s.toList ++ d.s.toList) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)]
    · simp
    · simp [List.nodup_append, Finset.nodup_toList]
      exact fun _ h => Finset.disjoint_left.mp dj h
  have g : Local S (fun j => dil ((c+d).w j) (x j)) := fun j => (h j).dil _
  rw [meld, g.fold_perm p (Finset.nodup_toList _),
    fold_append (zone_disj (Finset.disjoint_coe.mpr dj))
      (fun _ hj => g.on (Finset.mem_toList.mp hj))
      (fold_on (fun _ hj => g.on (Finset.mem_toList.mp hj))),
    subfold x (.left dj), subfold x (.right dj)]

theorem meld_scale (x : ℕ → F M) (c : Load) {t : ℝ} (pos : 0 < t) :
    meld (c.scale t) x = dil t (meld c x) := by
  unfold meld
  rw [Load.scale_s]
  induction c.s.toList with
  | nil => simp [fold]
  | cons j l ih =>
    simp only [fold, List.foldr] at ih ⊢
    rw [ih, dil_cadd, dil_dil pos.le (c.nonneg _), c.scale_w pos]

theorem Local.meld_perm (h : Local S x) (π : Equiv.Perm ℕ)
    (e : RIso M M) (transport : ∀ j, run e (x j) = x (π j)) (c : Load) :
    run e (meld c x) = meld (c.perm π) x := by
  have p : (c.perm π).s.toList.Perm (c.s.toList.map π) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map π.injective)]
    simp [← Equiv.eq_symm_apply]
  have g : Local S (fun j => dil ((c.perm π).w j) (x j)) := fun j => (h j).dil _
  unfold meld
  rw [g.fold_perm p (Finset.nodup_toList _)]
  induction c.s.toList with
  | nil => simp [fold]
  | cons j l ih =>
    simp only [fold, List.foldr, List.map_cons] at ih ⊢
    rw [run_cadd, run_dil, transport, ih, Load.perm_w, Equiv.symm_apply_apply]

theorem meld_center (h : ∀ j, len (x j) = 0) (c : Load) : len (meld c x) = 0 := by
  unfold meld
  induction c.s.toList with
  | nil => simp [fold]
  | cons j l ih =>
    simp only [fold, List.foldr] at ih ⊢
    rw [len_cadd, ih, len_dil (c.nonneg j), h, mul_zero, add_zero]

theorem meld_capped (h : ∀ j, Capped (x j)) (c : Load) : Capped (meld c x) := by
  unfold meld
  induction c.s.toList with
  | nil => exact capped_zero
  | cons j l ih => exact ((h j).dil _).cadd ih

theorem Local.meld_unit (h : Local S x) (mean : ∀ j, len (x j) = 0)
    (unit : ∀ j, size (x j) = 1) (c : Load) : size (meld c x) ^ 2 = c.v := by
  induction c using Load.meld_ind with
  | zero => simp [meld_zero]
  | single c j eq =>
    rw [meld_single x eq, size_dil (c.nonneg j), unit, mul_one, c.v_single eq]
  | add c d dj ih jh =>
    rw [h.meld_add dj, size_sq_cadd, ih, jh, Load.v_add dj,
      S.pair_eq (zone_disj (Finset.disjoint_coe.mpr dj)) (h.meld_on _) (h.meld_on _),
      meld_center mean, zero_mul, mul_zero, add_zero]

end OAI.NumberTheory.BSD.RADCOM.C14.Crash
