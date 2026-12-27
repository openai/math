module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Cos
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
Elementary spectral-sequence arguments on Slices by explicit diagram
chase; bottom-edge helpers.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Slices
open Plate

variable {A B : DG} {S T : Slices}

def Positive (S : Slices) : Prop := ∀ n, (S.X n).GE 0

theorem Positive.zero (h : S.Positive) {k : ℤ} {x} (hx : S.total.Deg k x)
    {n : ℕ} (hn : k < n) : S.get n x = 0 :=
  h n (sub_neg.mpr hn) (S.deg_iff.mp hx n)

namespace Start

/-- Horizontal exactness, as a sequence of complexes. -/
structure Sharp (f : Start A S) : Prop where
  inj : Function.Injective f.base
  first : ∀ x, S.δ 0 x = 0 → ∃ y, f.base y = x
  rest : ∀ n x, S.δ (n+1) x = 0 → ∃ y, S.δ n y = x

variable {f : Start A S}

private theorem Sharp.clear (h : f.Sharp) (x : S.total)
    (a : A) (e : S.total.d x = f.total a) :
    ∃ y b, x = S.total.d y + f.total b := by
  obtain ⟨k,hk⟩ := S.finite x
  induction k generalizing x with
  | zero =>
    have l := congrArg (S.get 1) e
    rw [S.get_d_succ,hk _ (by decide),map_zero,tw_zero,zero_add,
      total_apply,S.get_atCol_ne (by decide)] at l
    obtain ⟨b,hb⟩ := h.first _ l
    refine ⟨0, b, ?_⟩
    rw [map_zero,zero_add,total_apply]
    apply S.ext
    rintro (_|n)
    · rw [S.get_atCol,hb]
    · rw [S.get_atCol_ne (by omega),hk _ (by omega)]
  | succ k ih =>
    have l := congrArg (S.get (k+2)) e
    rw [S.get_d_succ,hk _ (by omega),map_zero,tw_zero,zero_add,
      total_apply,S.get_atCol_ne (by omega)] at l
    obtain ⟨v,hv⟩ := h.rest k _ l
    have sh (n) (hn : n > k) :
        S.get n (x - S.total.d (S.atCol k v)) = 0 := by
      rw [map_sub,S.d_atCol,map_add,S.get_atCol_ne (by omega),zero_add,hv]
      by_cases he : n = k+1
      · subst n; rw [S.get_atCol,sub_self]
      · rw [S.get_atCol_ne he,hk _ (by omega),sub_self]
    obtain ⟨y,b,he⟩ := ih (x - S.total.d (S.atCol k v)) (by simp [e]) sh
    refine ⟨S.atCol k v + y,b,?_⟩
    rw [map_add,add_assoc,← he,add_sub_cancel]

end Start

private def Solves (f : A.Hom B) : Prop :=
  ∀ k (x : B) (a : A), B.Deg k x → A.Deg (k+1) a →
    B.d x = f a → A.d a = 0 → ∃ y b,
      B.d y + f b = x ∧ A.d b = a ∧ B.Deg (k-1) y ∧ A.Deg k b

private theorem qi_iff_solves (f : A.Hom B) : f.QI ↔ Solves f := by
  constructor
  · intro h k x a hx ha e da
    have z : A.cl a da = 0 :=
      h.injective (by rw [map_zero, f.H_cl, DG.cl_eq_zero]; exact ⟨x,e⟩)
    obtain ⟨b', hb'⟩ := (DG.cl_eq_zero _).mp z
    have hz : B.Cycle (x - f b') := by simp [DG.Cycle,e,hb']
    obtain ⟨c,hc⟩ := h.surjective (B.cl (x - f b') hz)
    induction c using DG.H_induction with
    | cl c dc =>
      rw [f.H_cl] at hc
      obtain ⟨y,hy⟩ := (DG.cl_eq ..).mp hc.symm
      rw [sub_sub, ←map_add] at hy
      refine ⟨B.part (k-1) y, A.part k (b'+c), ?_, ?_, DG.deg_part .., DG.deg_part ..⟩
      · rw [← B.part_d, hy,map_sub,hx.eq]
        simp
      · rw [DG.d_part,map_add,dc.eq,add_zero,hb',ha.eq]
  · intro h
    constructor
    · apply f.H.injective_of_deg
      intro k c hc
      obtain ⟨a,da,ha,rfl⟩ := hc.exists_cl
      rw [f.H_cl, DG.cl_eq_zero, DG.cl_eq_zero]
      intro hx
      obtain ⟨x,hx,e⟩ := hx.lift_deg (f.deg₀ ha)
      obtain ⟨_,b,_,hb,_⟩ := h (k-1) x a hx (by simpa) e da.eq
      exact ⟨b,hb⟩
    · apply f.H.surjective_of_deg
      intro k c hc
      obtain ⟨x,dx,hx,rfl⟩ := hc.exists_cl
      obtain ⟨y,b,e,hb,_⟩ := h k x 0 hx (by simp) (by simp [dx.eq]) (by simp)
      refine ⟨A.cl b hb, ?_⟩
      rw [f.H_cl]
      symm
      exact (DG.cl_eq ..).mpr ⟨y, by rw [←e,add_sub_cancel_right]⟩

theorem Start.Sharp.qi {f : Start A S} (h : f.Sharp) : f.total.QI := by
  rw [qi_iff_solves]
  intro k x a hx ha e _
  obtain ⟨y, b, he⟩ := h.clear x a e
  rw [he,map_add,S.total.d_d,zero_add,f.total.d_apply₀] at e
  have hb : A.d b = a := h.inj ((S.atCol_injective 0) e)
  refine ⟨S.total.part (k-1) y, A.part k b, ?_, ?_, DG.deg_part .., DG.deg_part ..⟩
  · simpa [hx.eq] using congrArg (S.total.part k) he.symm
  · rw [DG.d_part,hb,ha.eq]

private def Below (S : Slices) (n : ℕ) (x : S.total) : Prop :=
  ∀ i < n, S.get i x = 0

private theorem Below.hit {n x} (h : Below S n x) :
    S.get n (S.total.d x) = tw n ((S.X n).d (S.get n x)) := by
  cases n
  · exact S.get_d_zero x
  · rw [S.get_d_succ,h _ (Nat.lt_succ_self _),map_zero,add_zero]

private theorem Below.vanish {n x} (h : Below S n x) {k : ℤ}
    (d : S.total.Deg k x) (p : S.Positive) (hn : k < n) : x = 0 := by
  apply S.ext
  intro i
  rw [map_zero]
  by_cases hi : i < n
  · exact h i hi
  exact p.zero d (by omega)

namespace Hom

variable (f : S.Hom T)

private theorem clear_one (n : ℕ) (qi : (f.app n).QI)
    {k x a} (dx : T.total.Deg k x) (da : S.total.Deg (k+1) a)
    (e : T.total.d x = f.total a) (z : S.total.d a = 0) (lx : Below T n x) (la : Below S n a) :
    ∃ y b, T.total.Deg (k-1) y ∧ S.total.Deg k b ∧
      Below T (n+1) (x - (T.total.d y + f.total b)) ∧ Below S (n+1) (a - S.total.d b) := by
  obtain ⟨y,b,he,hb,dy,db⟩ := (qi_iff_solves _).mp qi (k-n) (tw n (T.get n x)) (S.get n a)
    ((T.deg_iff.mp dx n).tw n) ((S.deg_iff.mp da n).cast (by omega))
    (by rw [map_tw, ←lx.hit, e, f.get_total])
    (by have v := la.hit; rw [z,map_zero] at v; simpa using v.symm)
  refine ⟨T.atCol n y, S.atCol n (tw n b), ?_, ?_, ?_, ?_⟩
  · rw [T.deg_atCol]
    exact dy.cast (by omega)
  · rw [S.deg_atCol]
    exact db.tw n
  · intro i hi
    rw [T.d_atCol,f.total_atCol,map_tw (f.app n),map_sub,map_add,map_add,T.get_atCol_ne hi.ne,add_zero]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [lx _ h,T.get_atCol_ne h.ne,T.get_atCol_ne h.ne,add_zero,sub_self]
    · rw [T.get_atCol,T.get_atCol, ←tw_add,he,tw_tw,sub_self]
  · intro i hi
    rw [S.d_atCol,map_tw (S.X n).d,tw_tw,hb,map_sub,map_add,S.get_atCol_ne hi.ne,add_zero]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · rw [la _ h,S.get_atCol_ne h.ne,sub_self]
    · rw [S.get_atCol,sub_self]

theorem total_qi (hs : S.Positive) (ht : T.Positive)
    (h : ∀ n, (f.app n).QI) : f.total.QI := by
  rw [qi_iff_solves]
  intro k x a dx da e z
  have aux (n : ℕ) :
      ∃ y b, T.total.Deg (k-1) y ∧ S.total.Deg k b ∧
        Below T n (x - (T.total.d y + f.total b)) ∧ Below S n (a - S.total.d b) := by
    induction n with
    | zero => exact ⟨0,0,by simp,by simp,fun _ hi => by omega,fun _ hi => by omega⟩
    | succ n ih =>
      obtain ⟨y,b,dy,db,ly,lb⟩ := ih
      obtain ⟨v,c,dv,dc,lv,lc⟩ := f.clear_one n (h n)
        (dx.sub ((dy.d.cast (by omega)).add (f.total.deg₀ db))) (da.sub db.d)
        (by simp [e]) (by simp [z]) ly lb
      refine ⟨y+v,b+c,dy.add dv,db.add dc,?_,?_⟩
      · rw [map_add,map_add,add_add_add_comm,←sub_sub]; exact lv
      · rw [map_add,←sub_sub]; exact lc
  obtain ⟨y,b,dy,db,ly,lb⟩ := aux (k.toNat+2)
  refine ⟨y,b,?_,?_,dy,db⟩
  · exact (sub_eq_zero.mp (ly.vanish (dx.sub ((dy.d.cast (by omega)).add (f.total.deg₀ db)))
      ht (by omega))).symm
  · exact (sub_eq_zero.mp (lb.vanish (da.sub db.d) hs (by omega))).symm

end Hom

/-- The row of vertical degree-0 cycles. -/
structure Ground (S : Slices) (x : S.total) : Prop where
  deg (n) : (S.X n).Deg 0 (S.get n x)
  cycle (n) : (S.X n).Cycle (S.get n x)

theorem ground_zero (S : Slices) : S.Ground 0 := ⟨by simp,by simp⟩

namespace Ground

theorem sub {x y} (hx : S.Ground x) (hy : S.Ground y) : S.Ground (x-y) where
  deg n := by rw [map_sub]; exact (hx.deg n).sub (hy.deg n)
  cycle n := by rw [map_sub]; exact (hx.cycle n).sub (hy.cycle n)

theorem d {x} (hx : S.Ground x) : S.Ground (S.total.d x) where
  deg
    | 0 => by rw [S.get_d_zero,(hx.cycle 0).eq]; simp
    | n+1 => by
      rw [S.get_d_succ,(hx.cycle (n+1)).eq,tw_zero,zero_add]
      exact (S.δ n).deg₀ (hx.deg n)
  cycle
    | 0 => by rw [S.get_d_zero]; simp
    | n+1 => by
      rw [S.get_d_succ,(hx.cycle (n+1)).eq,tw_zero,zero_add]
      exact (S.δ n).cycle (hx.cycle n)

theorem total {x} (hx : S.Ground x) (f : S.Hom T) : T.Ground (f.total x) where
  deg n := (f.app n).deg₀ (hx.deg n)
  cycle n := (f.app n).cycle (hx.cycle n)

theorem off {x} (hx : S.Ground x) {k : ℤ} (h : S.total.Deg k x)
    {n : ℕ} (hn : k ≠ n) : S.get n x = 0 :=
  (S.deg_iff.mp h n).eq.symm.trans ((hx.deg n).eq_zero (sub_ne_zero.mpr hn))

/-- Read only the vertical cohomology classes. -/
noncomputable def part {x} (hx : S.Ground x) (n) : (S.X n).H :=
  (S.X n).cl _ (hx.cycle n)

theorem lift {x} (hx : S.Ground x)
    (w : ∀ n, (S.X n).H.Hom (T.X n).H) :
    ∃ y, ∃ hy : T.Ground y, ∀ n, w n (hx.part n) = hy.part n := by
  have aux (n) : ∃ z, ∃ c : (T.X n).Cycle z,
      (T.X n).Deg 0 z ∧ w n (hx.part n) = (T.X n).cl z c ∧ (S.get n x = 0 → z = 0) := by
    by_cases h : S.get n x = 0
    · have e : hx.part n = 0 :=
        (DG.cl_congr h).trans (DG.cl_zero _)
      exact ⟨0, DG.cycle_zero _, DG.deg_zero .., by rw [e,map_zero,DG.cl_zero], fun _ => rfl⟩
    · obtain ⟨z,c,d,e⟩ := ((w n).deg₀ (DG.Deg.cl (hx.deg n) (hx.cycle n))).exists_cl
      exact ⟨z,c,d,e.symm,fun hz => False.elim (h hz)⟩
  choose z c d e f using aux
  obtain ⟨k,hk⟩ := S.finite x
  obtain ⟨y,ey⟩ := T.exists_get z k (fun n hn => f n (hk n hn))
  exact ⟨y, ⟨fun n => ey n ▸ d n, fun n => ey n ▸ c n⟩,
    fun n => (e n).trans (DG.cl_congr (ey n).symm)⟩

theorem ext {x y} (hx : S.Ground x) (hy : S.Ground y) (p : S.Positive)
    (h : ∀ n, hx.part n = hy.part n) : x = y := by
  apply S.ext
  intro n
  obtain ⟨z,d,e⟩ := ((DG.cl_eq ..).mp (h n)).lift_deg ((hx.deg n).sub (hy.deg n))
  rw [p n (by decide) d,map_zero] at e
  exact sub_eq_zero.mp e.symm

theorem map_part {x} (hx : S.Ground x) (f : S.Hom T) (n) :
    (f.app n).H (hx.part n) = (hx.total f).part n :=
  (f.app n).H_cl ..

theorem of_map_zero {x} (hx : S.Ground x) (f : S.Hom T)
    (p : S.Positive) (qi : ∀ n, (f.app n).QI) (h : f.total x = 0) : x = 0 := by
  refine hx.ext S.ground_zero p fun n => (qi n).injective ?_
  rw [map_part,map_part]
  exact DG.cl_congr (congrArg _ (h.trans (map_zero _).symm))

end Ground

theorem Positive.of_supported (p : S.Positive) (m : ℕ) {x} (d : S.total.Deg m x)
    (lo : ∀ i < m, S.get i x = 0) (h : S.Ground (S.total.d x)) : S.Ground x := by
  have off (n) (ne : n ≠ m) : S.get n x = 0 :=
    (lt_or_gt_of_ne ne).elim (lo n) (fun g => p.zero d (by omega))
  constructor
  · intro n
    by_cases e : n = m
    · exact (S.deg_iff.mp d n).cast (by omega)
    · simp [off n e]
  · intro n
    by_cases e : n = m
    · subst n
      have := h.off d.d (n := m) (by omega)
      rwa [Below.hit lo,tw_eq_zero] at this
    · simp [off n e]

theorem Positive.of_zero (p : S.Positive) {x} (d : S.total.Deg 0 x)
    (h : S.Ground (S.total.d x)) : S.Ground x :=
  p.of_supported 0 d (fun _ hi => by omega) h

theorem Positive.of_one (p : S.Positive) {x} (d : S.total.Deg 1 x)
    (lo : S.first x = 0) (h : S.Ground (S.total.d x)) : S.Ground x :=
  p.of_supported 1 d (by intro i hi; obtain rfl : i = 0 := (by omega); exact lo) h

theorem Positive.correct (p : S.Positive) {x} (d : S.total.Deg 1 x)
    (h : S.Ground (S.total.d x)) (lo : (S.X 0).Boundary (S.first x)) :
    ∃ y, S.Ground y ∧ S.total.Deg 1 y ∧ S.total.Boundary (y - x) := by
  obtain ⟨u,du,e⟩ := lo.lift_deg (S.first.deg₀ d)
  let z := S.atCol 0 u
  have dy : S.total.Deg 1 (x - S.total.d z) := d.sub
    ((S.deg_atCol 0 0 u).mpr du).d
  refine ⟨_,p.of_one dy ?_ (by simpa),dy,-z,?_⟩
  · rw [map_sub,←S.first.d_apply₀,show S.first z = u from S.get_atCol 0 u]
    exact sub_eq_zero.mpr e.symm
  · rw [map_neg,sub_right_comm,sub_self,zero_sub]

theorem Ground.first_zero {x} (h : S.Ground x)
    {k} (d : S.total.Deg k x) (ne : k ≠ 0) :
    S.first x = 0 := h.off d ne

theorem Ground.first_cycle {x} (h : S.Ground (S.total.d x))
    (d : S.total.Deg 1 x) : (S.X 0).Cycle (S.first x) := by
  rw [DG.cycle_iff,S.first.d_apply₀]
  exact h.first_zero d.d (by decide)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Slices
