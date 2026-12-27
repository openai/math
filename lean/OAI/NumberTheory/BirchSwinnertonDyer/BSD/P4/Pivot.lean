module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.OK
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Weave

/-!
# Picking an occurrence of largest cutoff

`Hit`, `Ceiling`, `Pivot` for picking a largest log cutoff on one axis.
Stability estimates incl. pulling one occurrence to the front by a weave.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wrd
open scoped Classical

variable {I J L α : Type}

namespace WW

section

variable (w : Wrd I) (x : I) (c : ℝ)

def Hit : Prop :=
  ∃ a d, (a, x, d) ∈ w.atoms ∧ c ≤ d

def Ceiling : Prop :=
  ∀ a d, (a, x, d) ∈ w.atoms → d ≤ c

structure Pivot (a : Letter) : Prop where
  mem : (a, x, c) ∈ w.atoms
  ceiling : w.Ceiling x c

theorem not_hit_iff : ¬ w.Hit x c ↔ w.All (fun a t => ¬Bleaching x c a t) := by
  simp [Hit, All, Bleaching]
  constructor
  · rintro h a y d hm rfl; exact h a d hm
  · exact fun h a d hm => h a x d hm rfl

theorem ceiling_iff :
    w.Ceiling x c ↔ w.All (fun _ t => t.1 = x → t.2 ≤ c) := by
  simp [Ceiling, All]
  constructor
  · rintro h a y d hm rfl; exact h a d hm
  · exact fun h a d hm => h a x d hm rfl

theorem mem_axes_iff_occurs :
    x ∈ w.axes ↔ ∃ a d, (a, x, d) ∈ w.atoms := by simp [axes]

theorem axes_empty_iff_short :
    w.axes = ∅ ↔ w.length = 0 := by
  induction w <;> simp_all

variable {w x c} {d : ℝ} {a : Letter} {z : Wrd I}

theorem Pivot.hit (h : w.Pivot x c a) : w.Hit x c := ⟨_,_,h.mem,le_rfl⟩

theorem Hit.le (h : w.Hit x c) (k : w.Ceiling x d) : c ≤ d := by
  obtain ⟨_,_,hm,hc⟩ := h
  exact hc.trans (k _ _ hm)

theorem Hit.length_lt (h : w.Hit x c) :
    (w.bleach x c).length < w.length := by
  obtain ⟨_,_,hm,hc⟩ := h
  exact length_erase_lt _ _ _ _ hm ⟨rfl,hc⟩

theorem bleach_self (h : ¬ w.Hit x c) : w.bleach x c = w :=
  erase_eq_self _ _ ((not_hit_iff ..).mp h)

theorem Ceiling.mono (h : w.Ceiling x c) (k : c ≤ d) : w.Ceiling x d :=
  fun _ _ hm => (h _ _ hm).trans k

theorem Ceiling.erase (h : w.Ceiling x c) (p) : (w.erase p).Ceiling x c :=
  fun _ _ hm => h _ _ ((atoms_erase_sublist ..).subset hm)

theorem exists_pivot (h : x ∈ w.axes) : ∃ a d, w.Pivot x d a := by
  let s := w.atoms.toFinset.filter fun t => t.2.1 = x
  have hs : s.Nonempty := by
    obtain ⟨a,d,hm⟩ := (mem_axes_iff_occurs ..).mp h
    exact ⟨(a,x,d), by simp [s,hm]⟩
  obtain ⟨⟨a,y,d⟩,hm,hmax⟩ := Finset.exists_max_image s (·.2.2) hs
  simp [s] at hm
  obtain ⟨hm,rfl⟩ := hm
  exact ⟨a,d,hm,fun b c hb => hmax (b,y,c) (by simp [s,hb])⟩

theorem ceiling_or_pivot (w : Wrd I) (x : I) (c : ℝ) :
    w.Ceiling x c ∨ ∃ a d, c < d ∧ w.Pivot x d a := by
  by_cases h : x ∈ w.axes
  · obtain ⟨a,d,hp⟩ := exists_pivot h
    rcases le_or_gt d c with h|h
    · exact .inl (hp.ceiling.mono h)
    · exact .inr ⟨a,d,h,hp⟩
  · exact .inl fun a d hm =>
      (h ((mem_axes_iff_occurs ..).mpr ⟨a,d,hm⟩)).elim

theorem Pivot.abs_le (h : w.Pivot x c a) :
    |c| ≤ w.radius := ((radius_le ..).mp le_rfl).2 _ _ h.mem

theorem hit_perm (h : w.atoms.Perm z.atoms) :
    w.Hit x c ↔ z.Hit x c := by simp_rw [Hit,h.mem_iff]

theorem ceiling_perm (h : w.atoms.Perm z.atoms) :
    w.Ceiling x c ↔ z.Ceiling x c := by simp_rw [Ceiling,h.mem_iff]

@[simp] theorem hit_mul :
    (w*z).Hit x c ↔ w.Hit x c ∨ z.Hit x c := by
  simp [Hit, or_and_right, exists_or]

@[simp] theorem ceiling_mul :
    (w*z).Ceiling x c ↔ w.Ceiling x c ∧ z.Ceiling x c := by simp [ceiling_iff]

theorem hit_reaxis {f : I → J} (hf : Function.Injective f) :
    (w.reaxis f).Hit (f x) c ↔ w.Hit x c := by
  rw [← not_iff_not, not_hit_iff, not_hit_iff]
  simp [Bleaching,hf.eq_iff]

theorem ceiling_reaxis {f : I → J} (hf : Function.Injective f) :
    (w.reaxis f).Ceiling (f x) c ↔ w.Ceiling x c := by
  simp [ceiling_iff,hf.eq_iff]

theorem no_hit_off (hoff : x ∉ w.axes) : ¬ w.Hit x c :=
  fun ⟨a,d,h,_⟩ => hoff ((mem_axes_iff_occurs ..).mpr ⟨a,d,h⟩)

theorem ceiling_off (hoff : x ∉ w.axes) : w.Ceiling x c :=
  fun a d h => (hoff ((mem_axes_iff_occurs ..).mpr ⟨a,d,h⟩)).elim

variable (k : Letter → ℝ)

theorem margin_eq_sum (w : Wrd I) (x : I) :
    w.margin k x = (w.atoms.map
      (fun t => if t.2.1 = x then k t.1 * Real.exp t.2.2 else 0)).sum := by
  induction w <;> simp_all

theorem margin_perm (h : w.atoms.Perm z.atoms) :
    w.margin k x = z.margin k x := by
  rw [margin_eq_sum,margin_eq_sum]
  exact (h.map _).sum_eq

theorem Ceiling.margin_le (h : w.Ceiling x c) {p : ℝ} (hp : 0 ≤ p)
    (hk : w.All (fun a _ => |k a| ≤ p)) :
    |w.margin k x| ≤ w.length * p * Real.exp c := by
  induction w with
  | base => simp
  | ins a y d =>
    rw [margin_ins,length_ins,Nat.cast_one,one_mul]
    split
    · next e =>
      have hd : d ≤ c := (ceiling_iff ..).mp h a (y,d) (by simp) e
      have ha : |k a| ≤ p := hk a (y,d) (by simp)
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      gcongr
    · rw [abs_zero]
      positivity
  | mul w z ih ih' =>
    rw [margin_mul,length_mul,Nat.cast_add,add_mul,add_mul]
    rw [ceiling_mul] at h
    rw [all_mul] at hk
    exact (abs_add_le ..).trans (add_le_add (ih h.1 hk.1) (ih' h.2 hk.2))

theorem margin_erase_le (p) (h : ∀ a, 0 ≤ k a) :
    (w.erase p).margin k x ≤ w.margin k x := by
  induction w using WW.ind with
  | base => exact le_rfl
  | atom =>
    rw [erase_atom]
    split
    · exact margin_nonneg _ _ h
    · exact le_rfl
  | mul _ _ ih ih' => exact add_le_add ih ih'

theorem radius_erase_le (p) :
    (w.erase p).radius ≤ w.radius :=
  (radius_le ..).mpr ⟨w.radius_nonneg, fun _ _ hm =>
    ((w.radius_le _).mp le_rfl).2 _ _ ((atoms_erase_sublist ..).subset hm)⟩

theorem radius_perm (h : w.atoms.Perm z.atoms) : w.radius = z.radius := by
  have e (r : ℝ) : w.radius ≤ r ↔ z.radius ≤ r := by
    simp_rw [radius_le,All,h.mem_iff]
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

end

/-- Bare remainders after an occurrence has been pulled out. -/
def peels (w : WW L) : Set (WW L) :=
  ind (motive := fun _ => Set (WW L))
    (fun _ => ∅) (fun _ _ => {1})
    (fun x y X Y => ((· * y) '' X) ∪ ((x * ·) '' Y)) w

theorem finite_peels (w : WW L) : w.peels.Finite := by
  induction w with
  | base => exact Set.finite_empty
  | atom => exact Set.finite_singleton _
  | mul _ _ ih ih' => exact (ih.image _).union (ih'.image _)

theorem peel {w : WW L} {a l} (hm : (a,l) ∈ w.atoms) :
    ∃ z, z.bare ∈ w.bare.peels ∧ Nonempty (Weave w (atom a l * z)) := by
  induction w with
  | base => simp at hm
  | atom b t =>
    simp only [atoms_atom,List.mem_singleton,Prod.mk.injEq] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact ⟨1,Set.mem_singleton _,⟨(Weave.rUnit _).symm⟩⟩
  | mul x y ih ih' =>
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨z,hz,⟨e⟩⟩ := ih hm
      exact ⟨z*y,.inl ⟨_,hz,rfl⟩,⟨(e.prod (.refl _)).trans (.assoc ..)⟩⟩
    · obtain ⟨z,hz,⟨e⟩⟩ := ih' hm
      exact ⟨x*z,.inr ⟨_,hz,rfl⟩,⟨((Weave.refl _).prod e).trans (.leftSwap ..)⟩⟩

def leftChild (w : WW L) : WW L :=
  ind (motive := fun _ => WW L) (fun _ => 1) (fun _ _ => 1) (fun x _ _ _ => x) w

def rightChild (w : WW L) : WW L :=
  ind (motive := fun _ => WW L) (fun _ => 1) (fun _ _ => 1) (fun _ y _ _ => y) w

end WW

variable {u : α → ℝ} {w z : α → Wrd I}

namespace WrdCtrl

theorem erase (h : WrdCtrl u w) (p : α → Letter → I × ℝ → Prop) :
    WrdCtrl u (fun i => (w i).erase (p i)) := by
  refine ⟨(h.bare.biUnion (fun w _ => w.finite_erasures)).subset ?_, h.radius.of_le ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact Set.mem_biUnion ⟨i,rfl⟩ (WW.bare_erase_mem_erasures ..)
  · intro i
    simp only [abs_of_nonneg (WW.radius_nonneg _)]
    exact WW.radius_erase_le _

theorem of_mul_left (h : WrdCtrl u (fun i => w i * z i)) : WrdCtrl u w := by
  refine ⟨(h.bare.image WW.leftChild).subset ?_, h.radius.of_le ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · intro i
    simp only [abs_of_nonneg (WW.radius_nonneg _)]
    exact le_max_left ..

theorem of_mul_right (h : WrdCtrl u (fun i => w i * z i)) : WrdCtrl u z := by
  refine ⟨(h.bare.image WW.rightChild).subset ?_, h.radius.of_le ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · intro i
    simp only [abs_of_nonneg (WW.radius_nonneg _)]
    exact le_max_right ..

theorem lin_pivot (h : WrdCtrl u w) {x : α → I} {c : α → ℝ}
    (hp : ∀ i, ∃ a, (w i).Pivot (x i) (c i) a) :
    Lin u c :=
  h.radius.of_le fun i => (hp i).choose_spec.abs_le.trans (le_abs_self _)

theorem margin_le (h : WrdCtrl u w) (k : Letter → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x c, (w i).Ceiling x c →
      |(w i).margin k x| ≤ C * Real.exp c := by
  obtain ⟨s,hs⟩ := h.letters
  obtain ⟨p,hp⟩ := (s.finite_toSet.image fun a => |k a|).bddAbove
  obtain ⟨n,hn⟩ := h.length_le
  refine ⟨n * |p|, by positivity, fun i x c hc => ?_⟩
  refine (hc.margin_le k (abs_nonneg p) ?_).trans ?_
  · exact (hs i).imp fun a _ ha => (hp ⟨a,ha,rfl⟩).trans (le_abs_self p)
  · gcongr
    exact hn i

theorem peel (h : WrdCtrl u w) {a : α → Letter} {x : α → I} {c : α → ℝ}
    (hm : ∀ i, (a i,x i,c i) ∈ (w i).atoms) :
    ∃ z : α → Wrd I, WrdCtrl u z ∧
      Nonempty (∀ i, WW.Weave (w i) (Wrd.ins (a i) (x i) (c i) * z i)) := by
  choose z hz he using fun i => WW.peel (hm i)
  let e (i : α) : WW.Weave (w i) (Wrd.ins (a i) (x i) (c i) * z i) := (he i).some
  refine ⟨z,⟨(h.bare.biUnion (fun w _ => w.finite_peels)).subset ?_, h.radius.of_le ?_⟩,⟨e⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact Set.mem_biUnion ⟨i,rfl⟩ (hz i)
  · intro i
    simp only [abs_of_nonneg (WW.radius_nonneg _)]
    rw [WW.radius_perm (e i).perm]
    exact le_max_right ..

end WrdCtrl

namespace ModelPlan

open Log P2
variable {M : ModelPlan} {n : ℕ∞} {b : Budget α} {B : α → AxBlock ℝ I}

theorem OK.of_sub (h : M.OK n b B w) (hz : WrdCtrl b.u z)
    (hs : ∀ i, (z i).atoms.Subperm (w i).atoms) :
    M.OK n b B z := by
  have le i : (z i).length ≤ (w i).length := (hs i).length_le
  rw [ok_iff]
  exact ⟨⟨h.allows,hz, fun i _ _ hm => h.accepts i _ _ ((hs i).subset hm),
      h.valid.weight.imp_right fun q i => Nat.eq_zero_of_le_zero ((le i).trans (q i).le)⟩,
    fun i => (Nat.cast_le.mpr (le i)).trans (h.length i)⟩

theorem OK.erase (h : M.OK n b B w) (p : α → Letter → I × ℝ → Prop) :
    M.OK n b B (fun i => (w i).erase (p i)) :=
  h.of_sub (h.ctrl.erase p) fun _ => (WW.atoms_erase_sublist ..).subperm

theorem OK.bleach (h : M.OK n b B w) (x : I) (c : α → ℝ) :
    M.OK n b B (fun i => (w i).bleach x (c i)) :=
  h.erase _

theorem OK.of_mul_left (h : M.OK n b B (fun i => w i * z i)) :
    M.OK n b B w :=
  h.of_sub h.ctrl.of_mul_left fun _ => (List.sublist_append_left ..).subperm

theorem OK.of_mul_right (h : M.OK n b B (fun i => w i * z i)) :
    M.OK n b B z :=
  h.of_sub h.ctrl.of_mul_right fun _ => (List.sublist_append_right ..).subperm

theorem Valid.of_sub (h : M.Valid b B w) (hz : WrdCtrl b.u z)
    (hs : ∀ i, (z i).atoms.Subperm (w i).atoms) :
    M.Valid b B z :=
  OK.of_sub (n := ⊤) h hz hs

theorem Valid.erase (h : M.Valid b B w) (p : α → Letter → I × ℝ → Prop) :
    M.Valid b B (fun i => (w i).erase (p i)) :=
  OK.erase (n := ⊤) h p

theorem Valid.bleach (h : M.Valid b B w) (x : I) (c : α → ℝ) :
    M.Valid b B (fun i => (w i).bleach x (c i)) :=
  h.erase _

theorem Valid.of_mul_left (h : M.Valid b B (fun i => w i * z i)) :
    M.Valid b B w :=
  OK.of_mul_left (n := ⊤) h

theorem Valid.of_mul_right (h : M.Valid b B (fun i => w i * z i)) :
    M.Valid b B z :=
  OK.of_mul_right (n := ⊤) h

end ModelPlan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
