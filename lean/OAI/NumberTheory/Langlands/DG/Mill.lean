module

public import OAI.NumberTheory.Langlands.DG.Weak
import OAI.NumberTheory.Langlands.DG.Quasi
import Mathlib.Tactic.Abel

/-!
# Mill: cohomology on an inverse limit

Milnor sequence in lifting form; comparison principle.
We use fibrant towers (degree-wise surjective).
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG

/-- Choosing a sequence by successive lifting. -/
lemma thread {α : ℕ → Sort*} (P : ∀ i, α i → Prop)
    (R : ∀ i, α i → α (i+1) → Prop) (start : ∃ x, P 0 x)
    (lift : ∀ i x, P i x → ∃ y, P (i+1) y ∧ R i x y) :
    ∃ f : ∀ i, α i, (∀ i, P i (f i)) ∧ ∀ i, R i (f i) (f (i+1)) := by
  obtain ⟨x,hx⟩ := start
  choose g hg h using lift
  let f (i : ℕ) : {x // P i x} :=
    Nat.rec ⟨x,hx⟩ (fun j y => ⟨g j y.val y.2,hg j y.val y.2⟩) i
  exact ⟨fun i => (f i).val,fun i => (f i).2,fun i => h i _ _⟩

variable {A B : Ch}

def Chain.GradeSurj (f : Chain A B) : Prop :=
  ∀ ⦃n y⦄, Deg n y → ∃ x, Deg n x ∧ f x = y


lemma Chain.GradeSurj.cycle {f : Chain A B} (h : f.GradeSurj)
    {n} (u : A.H n) (y : B.cycles n) (e : f.homology n u = B.π n y) :
    ∃ x : A.cycles n, A.π n x = u ∧ f x = y.val := by
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ u
  obtain ⟨b,hb,db⟩ := (B.π_eq_zero_iff n (y - f.cycles n x)).mp
    (by rw [map_sub]; exact sub_eq_zero.mpr e.symm)
  obtain ⟨a,ha,rfl⟩ := h hb
  let z : A.cycles n := ⟨A.d a,by simpa using ha.d, A.dd _⟩
  have zz := (A.π_eq_zero_iff _ z).mpr ⟨a,ha,rfl⟩
  refine ⟨x + z,by rw [map_add, zz, add_zero]; rfl,?_⟩
  change f (x.val + A.d a) = y.val
  change B.d (f a) = y.val - f x at db
  rw [map_add, ← f.d, db, add_sub_cancel]

/-- Degreewise limit of a tower. -/
structure Mill (A : Ch) where
  obj : ℕ → Ch
  leg (i) : Chain A (obj i)
  down (i) : Chain (obj (i+1)) (obj i)
  comm (i x) : down i (leg (i+1) x) = leg i x
  sep {x y} : (∀ i, leg i x = leg i y) → x = y
  glue {n} (x : ∀ i, obj i) : (∀ i, Deg n (x i)) →
    (∀ i, down i (x (i+1)) = x i) → ∃ a, Deg n a ∧ ∀ i, leg i a = x i
  surj (i) : (down i).GradeSurj

namespace Mill

variable (M : Mill A)

lemma glue_H {n} (u : ∀ i, (M.obj i).H n)
    (h : ∀ i, (M.down i).homology n (u (i+1)) = u i) :
    ∃ a, ∀ i, (M.leg i).homology n a = u i := by
  obtain ⟨x,hx,c⟩ := thread (fun i x => (M.obj i).π n x = u i)
    (fun i x y => M.down i y = x.val)
    (Submodule.mkQ_surjective _ _)
    (fun i x e => (M.surj i).cycle _ x ((h i).trans e.symm))
  obtain ⟨a,ha,eq⟩ := M.glue _ (fun i => (x i).2.1) c
  have z : A.d a = 0 := M.sep fun i => by
    rw [← (M.leg i).d, eq, map_zero]
    exact (x i).2.2
  refine ⟨A.π n ⟨a,ha,z⟩, fun i => ?_⟩
  rw [Chain.homology_π, ← hx]
  exact congrArg _ (Subtype.ext (eq i))

lemma sep_H {n}
    (h : ∀ i, Function.Surjective ((M.down i).homology (n-1))) {u v : A.H n}
    (e : ∀ i, (M.leg i).homology n u = (M.leg i).homology n v) : u = v := by
  obtain ⟨x,ex⟩ : ∃ x, A.π n x = u - v := Submodule.mkQ_surjective _ _
  have null (i) := ((M.obj i).π_eq_zero_iff n ((M.leg i).cycles n x)).mp (by
    rw [← Chain.homology_π,ex,map_sub,e,sub_self])
  let P i a := Deg (n-1) a ∧ (M.obj i).d a = M.leg i x
  have step (i a) (ha : P i a) : ∃ b, P (i+1) b ∧ M.down i b = a := by
    obtain ⟨b,hb,db⟩ := null (i+1)
    change _ = M.leg (i+1) x at db
    have da : (M.obj i).d (a - M.down i b) = 0 := by
      rw [map_sub,(M.down i).d,db,M.comm,ha.2,sub_self]
    let z : (M.obj i).cycles (n-1) :=
      ⟨_,ha.1.sub ((M.down i).deg hb),da⟩
    obtain ⟨w,hw⟩ := h i ((M.obj i).π _ z)
    obtain ⟨y,_,ey⟩ := (M.surj i).cycle w z hw
    change _ = a - M.down i b at ey
    exact ⟨b + y.val, ⟨hb.add y.2.1,by rw [map_add,y.2.2,db,add_zero]⟩,
      by rw [map_add,ey,add_sub_cancel]⟩
  obtain ⟨z,hz,c⟩ := thread P _ (null 0) step
  obtain ⟨a,ha,ea⟩ := M.glue z (fun i => (hz i).1) c
  rw [← sub_eq_zero,← ex,A.π_eq_zero_iff]
  exact ⟨a,ha,M.sep fun i => by rw [← (M.leg i).d,ea]; exact (hz i).2⟩

variable (N : Mill B)

lemma compare (f : Chain A B) (g : ∀ i, Chain (M.obj i) (N.obj i))
    (legs : ∀ i x, N.leg i (f x) = g i (M.leg i x))
    (square : ∀ i x, N.down i (g (i+1) x) = g i (M.down i x))
    (quasi : ∀ i, (g i).QuasiIso) : f.QuasiIso := by
  rw [Chain.quasiIso_iff]
  intro n r s hr dr hs ds
  let P i (w : M.obj i × N.obj i) :=
    Deg n w.1 ∧ Deg (n-1) w.2 ∧ (M.obj i).d w.1 = M.leg i r ∧
      g i w.1 + (N.obj i).d w.2 = N.leg i s
  have solve (i) : ∃ w, P i w := by
    obtain ⟨u,v,h⟩ := (quasi i).fill n ((M.leg i).deg hr)
      (by rw [(M.leg i).d,dr,map_zero]) ((N.leg i).deg hs)
      (by rw [(N.leg i).d,ds,legs])
    exact ⟨(u,v),h⟩
  have step (i w) (h : P i w) : ∃ z, P (i+1) z ∧
      (M.down i z.1 = w.1 ∧ N.down i z.2 = w.2) := by
    obtain ⟨⟨u,v⟩,hu,hv,du,dv⟩ := solve (i+1)
    dsimp only at hu hv du dv
    have ha := h.1.sub ((M.down i).deg hu)
    have hb := ((N.down i).deg hv).sub h.2.1
    rw [show n = 1+(n-1) by omega] at ha
    have za : (M.obj i).d (w.1 - M.down i u) = 0 := by
      rw [map_sub,h.2.2.1,(M.down i).d,du,M.comm,sub_self]
    have zb : (N.obj i).d (N.down i v - w.2) = g i (w.1 - M.down i u) := by
      have e := congrArg (N.down i) dv
      rw [map_add,square,← (N.down i).d,N.comm,← h.2.2.2] at e
      rw [map_sub,map_sub,sub_eq_sub_iff_add_eq_add]
      exact (add_comm ..).trans e
    obtain ⟨a,b,ha,hb,da,db⟩ := (quasi i).fill (n-1) ha za hb zb
    obtain ⟨a,ha',rfl⟩ := M.surj i ha
    obtain ⟨b,hb',rfl⟩ := N.surj i hb
    refine ⟨(u + (M.obj (i+1)).d a, v - (g (i+1) a + (N.obj (i+1)).d b)), ?_, ?_⟩
    · unfold P
      dsimp only
      refine ⟨hu.add (by simpa using ha'.d),
        hv.sub (((g _).deg ha').add (by simpa using hb'.d)), ?_, ?_⟩
      · rw [map_add,Ch.dd,du,add_zero]
      · rw [map_add,map_sub,map_add,(g _).d,Ch.dd,← dv]
        abel
    · dsimp only
      rw [map_add,← (M.down i).d,da,add_sub_cancel,
        map_sub,map_add,square,← (N.down i).d,db,sub_sub_cancel]
      exact ⟨rfl,rfl⟩
  obtain ⟨w,hw,c⟩ := thread P _ (solve 0) step
  obtain ⟨u,hu,eu⟩ := M.glue _ (fun i => (hw i).1) (fun i => (c i).1)
  obtain ⟨v,hv,ev⟩ := N.glue _ (fun i => (hw i).2.1) (fun i => (c i).2)
  refine ⟨u,v,hu,hv,M.sep ?_,N.sep ?_⟩
  · intro i
    rw [← (M.leg i).d,eu]
    exact (hw i).2.2.1
  intro i
  rw [map_add,legs,eu,← (N.leg i).d,ev]
  exact (hw i).2.2.2

end Mill

lemma anchored {α : ℕ → Type*} (d : ∀ i, α (i+1) → α i)
    (surj : ∀ i, Function.Surjective (d i)) (i) (x : α i) :
    ∃ f : ∀ i, α i, f i = x ∧ ∀ j, d j (f (j+1)) = f j := by
  induction i generalizing α with
  | zero =>
    obtain ⟨f,h,c⟩ := thread (fun i a => ∀ e : i = 0, HEq a x)
      (fun i a b => d i b = a) ⟨x,fun _ => HEq.rfl⟩ (by
        intro i a _
        obtain ⟨b,rfl⟩ := surj i a
        exact ⟨b,by simp,rfl⟩)
    exact ⟨f,eq_of_heq (h 0 rfl),c⟩
  | succ i ih =>
    obtain ⟨f,h,c⟩ := ih (α := fun i => α (i+1))
      (fun i => d _) (fun _ => surj _) x
    refine ⟨fun i => Nat.casesOn i (d 0 (f 0)) f,h,?_⟩
    rintro (_|j)
    · rfl
    exact c j

namespace Mill

variable (M : Mill A)

lemma leg_gradeSurj (i) : (M.leg i).GradeSurj := by
  intro n y hy
  obtain ⟨x,e,c⟩ := anchored (α := fun i => (M.obj i).piece n)
    (fun i x => ⟨M.down i x,(M.down i).deg x.2⟩) (by
      intro i x
      obtain ⟨y,hy,e⟩ := M.surj i x.2
      exact ⟨⟨y,hy⟩,Subtype.ext e⟩) i ⟨y,hy⟩
  obtain ⟨a,ha,k⟩ := M.glue _ (fun j => (x j).2)
    (fun j => congrArg Subtype.val (c j))
  exact ⟨a,ha,(k i).trans (congrArg Subtype.val e)⟩

lemma leg_surjective (i) : Function.Surjective (M.leg i) := by
  intro y
  refine (M.obj i).ind (fun y => ∃ x, M.leg i x = y) ?_ ?_ y
  · intro n x hx
    obtain ⟨a,_,h⟩ := M.leg_gradeSurj i hx
    exact ⟨a,h⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add ..⟩

lemma compare_legs (N : Mill B) (f : Chain A B) (g : ∀ i, Chain (M.obj i) (N.obj i))
    (legs : ∀ i x, N.leg i (f x) = g i (M.leg i x))
    (quasi : ∀ i, (g i).QuasiIso) : f.QuasiIso :=
  M.compare N f g legs (by
    intro i x
    obtain ⟨x,rfl⟩ := M.leg_surjective _ x
    rw [← legs,N.comm,legs,M.comm]) quasi

lemma comm_H (i) {n} (x : A.H n) :
    (M.down i).homology n ((M.leg (i+1)).homology n x) =
      (M.leg i).homology n x := by
  obtain ⟨x,e⟩ : ∃ y, A.π n y = x := Submodule.mkQ_surjective _ _
  rw [← e,Chain.homology_π,Chain.homology_π,Chain.homology_π]
  exact congrArg _ (Subtype.ext (M.comm i x))

lemma leg_quasiIso (q : ∀ i, (M.down i).QuasiIso) (i) : (M.leg i).QuasiIso := by
  intro n
  constructor
  · intro x y e
    apply M.sep_H (fun i => (q i _).2)
    have h (j) : ((M.leg j).homology n x = (M.leg j).homology n y) ↔
        (M.leg 0).homology n x = (M.leg 0).homology n y := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← (q j n).1.eq_iff,M.comm_H,M.comm_H]
        exact ih
    exact fun j => (h j).mpr ((h i).mp e)
  · intro y
    obtain ⟨x,h,c⟩ := anchored (α := fun j => (M.obj j).H n) (fun j => (M.down j).homology n)
      (fun j => (q j n).2) i y
    obtain ⟨a,e⟩ := M.glue_H x c
    exact ⟨a,(e i).trans h⟩

end Mill
end OAI.NumberTheory.Langlands.DG
