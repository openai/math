module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Lens

/-!
# Completion at the sector probes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Lens

open Function Finset DC
open scoped Classical

variable {R : Type} [Ring R] {J : Finset ℕ} {C : Type} {h : ℝ}
  {G : Germ R h} (L : Lens J C G)
  {s t r : Finset ℕ} {u v : Tape C} {D E : ShortFan h}

/-- Presenting the completed slots from a source.
Restriction-compatible formulas onto each probe coordinate. -/
structure Display (u : Tape C) (A : Easel R J) where
  showAt (s k D) : L.probe s u D → (A.obj s k →ₗ[R] G.val D)
  comm {s t : Finset ℕ} (a : s ⊆ t) (k l)
    {D E : ShortFan h} (p : L.probe t u D) (q : L.probe s u E) (b : D ≤ E) (x) :
    L.e u D (G.res b (showAt s k E q x)) = showAt t l D p (A.arr a k l x)
  dense (s k D p y) : ∃ x, showAt s k D p x = L.e u D y

namespace Display

variable {L} {A : Easel R J}
  (F : L.Display u A)

/-- Source to slot completion. -/
def into (s k) : A.obj s k →ₗ[R] L.slot s u :=
  let f (D) := if p : L.probe s u D then F.showAt s k D p else 0
  (LinearMap.pi f).codRestrict _ (by
    intro x
    refine show L.Entry .. from ⟨?_, ?_⟩
    · intro D n
      simp [f,n]
    · intro D E p q b
      simp only [LinearMap.pi_apply, f, dite_eq_left p, dite_eq_left q]
      rw [F.comm le_rfl k k p q b,A.self])

theorem read (s k D p x) : (F.into s k x).val D = F.showAt s k D p x := by
  simp [into,p]

def pipe : A.Pipe (L.line u) where
  app := F.into
  comm a k l x := by
    refine L.slot_ext (fun D p => ?_)
    obtain ⟨E,q,b⟩ := L.extend k l a p
    change (L.arr u a k l _).val D = _
    rw [L.arr_read a k l _ p q b,F.read _ k E q,F.read _ l D p,F.comm a k l p q b]

theorem approx (k) (p : L.probe s u D) (y : L.slot s u) :
    ∃ x, F.showAt s k D p x = y.val D := by
  rw [← L.fixed y D]
  exact F.dense ..

theorem down (k) (p : L.probe s u D) (q : L.probe s u E) (b : D ≤ E)
    {x} {y : L.slot s u} (h : F.showAt s k E q x = y.val E) :
    F.showAt s k D p x = y.val D := by
  rw [← (L.entry y).read p q b,← h,F.comm le_rfl k k p q b,A.self]

theorem inj (k)
    (h : ∀ x, (∀ D p, F.showAt s k D p x = 0) → x = 0) :
    Injective (F.into s k) :=
  (injective_iff_map_eq_zero _).mpr (fun x e =>
    h x (fun D p => by rw [← F.read,e]; rfl))

/-- A tower cofinal with probes. -/
structure Cofinal {B : ℕ → Easel R J} (g : ∀ n, A.Pipe (B n)) : Prop where
  epic (n s k) : Surjective ((g n).app s k)
  up (n s k) : ∃ D p, (F.showAt s k D p).ker ≤ ((g n).app s k).ker
  down (s k D p) : ∃ n, ((g n).app s k).ker ≤ (F.showAt s k D p).ker

variable {B : ℕ → Easel R J} {g : ∀ n, A.Pipe (B n)}

namespace Cofinal

variable {F} (H : F.Cofinal g)

private theorem agree (k) (n) (p : L.probe s u D)
    (hp : (F.showAt s k D p).ker ≤ ((g n).app s k).ker)
    {x y} (e : F.showAt s k D p x = F.showAt s k D p y) :
    (g n).app s k x = (g n).app s k y :=
  sub_eq_zero.mp (by
    rw [← map_sub]
    exact LinearMap.mem_ker.mp (hp (LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self]))))

include H

/-- Slot value at one tower level. -/
private theorem readout_exists (s k n) (y : L.slot s u) :
    ∃ z, ∀ D p, (F.showAt s k D p).ker ≤ ((g n).app s k).ker →
      ∀ x, F.showAt s k D p x = y.val D → z = (g n).app s k x := by
  obtain ⟨D,p,hp⟩ := H.up n s k
  obtain ⟨x,hx⟩ := F.approx k p y
  refine ⟨(g n).app s k x, fun E q hq v hv => ?_⟩
  obtain ⟨_,r,a,b⟩ := L.join k p q
  obtain ⟨w,hw⟩ := F.approx k r y
  exact (agree k n p hp (hx.trans (F.down _ p r a hw).symm)).trans
    (agree k n q hq ((F.down _ q r b hw).trans hv.symm))

private def val (s k n) (y) := (H.readout_exists s k n y).choose

private theorem read (k n) (p : L.probe s u D)
    (hp : (F.showAt s k D p).ker ≤ ((g n).app s k).ker)
    {x} {y : L.slot s u} (hx : F.showAt s k D p x = y.val D) :
    H.val s k n y = (g n).app s k x :=
  (H.readout_exists s k n y).choose_spec D p hp x hx

private def through (n) : (L.line u).Pipe (B n) where
  app s k :=
    { toFun := H.val s k n
      map_add' := by
        intro x y
        obtain ⟨_,p,hp⟩ := H.up n s k
        obtain ⟨v,hv⟩ := F.approx k p x
        obtain ⟨w,hw⟩ := F.approx k p y
        rw [H.read k n p hp hv,H.read k n p hp hw,← map_add]
        exact H.read k n p hp (by rw [map_add,hv,hw]; rfl)
      map_smul' := by
        intro c x
        obtain ⟨_,p,hp⟩ := H.up n s k
        obtain ⟨v,hv⟩ := F.approx k p x
        rw [RingHom.id_apply,H.read k n p hp hv,← map_smul]
        exact H.read k n p hp (by rw [map_smul,hv]; rfl) }
  comm {s t} a k l y := by
    change (B n).arr a k l (H.val s k n y) = H.val t l n (L.arr u a k l y)
    obtain ⟨D,p,hp⟩ := H.up n t l
    obtain ⟨_,q,b⟩ := L.extend k l a p
    obtain ⟨_,r,hr⟩ := H.up n s k
    obtain ⟨_,v,c,d⟩ := L.join k q r
    obtain ⟨x,hx⟩ := F.approx k v y
    have eq : F.showAt t l D p (A.arr a k l x) = (L.arr u a k l y).val D := by
      rw [L.arr_read a k l y p v (b.trans c),← hx]
      exact (F.comm a k l p v (b.trans c) x).symm
    rw [H.read k n r hr (F.down k r v d hx), H.read l n p hp eq, (g n).comm]

open Filter in
theorem limit (step : ∀ n, (B (n+1)).Pipe (B n))
    (comm : ∀ n s k x, (step n).app s k ((g (n+1)).app s k x) = (g n).app s k x) :
    Nonempty (Easel.Limit (L.line u) B step) := by
  refine ⟨H.through,?_,?_,?_⟩
  · intro n s k y
    change (step n).app s k (H.val s k (n+1) y) = H.val s k n y
    obtain ⟨_,p,hp⟩ := H.up (n+1) s k
    obtain ⟨x,hx⟩ := F.approx k p y
    rw [H.read _ _ _ hp hx,comm]
    symm
    refine H.read _ _ _ (hp.trans ?_) hx
    intro v hv
    exact LinearMap.mem_ker.mpr (by rw [← comm, LinearMap.mem_ker.mp hv, map_zero])
  · intro s k y hy
    refine L.slot_ext (fun D p => ?_)
    obtain ⟨n,hn⟩ := H.down s k D p
    obtain ⟨_,q,hq⟩ := H.up n s k
    obtain ⟨_,r,a,b⟩ := L.join k p q
    obtain ⟨x,hx⟩ := F.approx k r y
    rw [← F.down k p r a hx]
    exact LinearMap.mem_ker.mp (hn (LinearMap.mem_ker.mpr
      ((H.read k n q hq (F.down k q r b hx)).symm.trans (hy n))))
  · intro s k z hz
    choose x hx using fun n => H.epic n s k (z n)
    have tail (n) : ∀ᶠ m in atTop, (g n).app s k (x m) = z n := by
      refine (eventually_ge_atTop n).mono (fun m hm => ?_)
      induction hm using Nat.decreasingInduction with
      | self => exact hx m
      | of_succ n _ ih => rw [← comm, ih, hz]
    have stable (D) : ∃ y, ∀ᶠ m in atTop, (F.into s k (x m)).val D = y := by
      by_cases p : L.probe s u D
      · obtain ⟨n,hn⟩ := H.down s k D p
        refine ⟨F.showAt s k D p (x n), (tail n).mono (fun m hm => ?_)⟩
        rw [F.read _ _ _ p, ← sub_eq_zero, ← map_sub]
        exact LinearMap.mem_ker.mp (hn (LinearMap.mem_ker.mpr
          (by rw [map_sub,hm,hx,sub_self])))
      · exact ⟨0, Eventually.of_forall (fun m => (L.entry _).off p)⟩
    choose y e using stable
    have ys : L.Entry s u y := by
      constructor
      · intro D p
        obtain ⟨_,eq⟩ := (e D).exists
        exact eq.symm.trans ((L.entry _).off p)
      · intro D E p q b
        obtain ⟨_,ed,ee⟩ := ((e D).and (e E)).exists
        rw [← ed, ← ee]
        exact (L.entry _).read p q b
    refine ⟨⟨y,ys⟩, fun n => ?_⟩
    obtain ⟨D,p,hp⟩ := H.up n s k
    obtain ⟨m,hm,em⟩ := ((tail n).and (e D)).exists
    rw [F.read _ _ _ p] at em
    exact (H.read k n p hp (y := ⟨y,ys⟩) em).trans hm

end Cofinal

theorem surj_one (k) (p : L.probe s u D) (inj : Injective (F.showAt s k D p)) :
    Surjective (F.into s k) := by
  intro y
  obtain ⟨x,hx⟩ := F.approx k p y
  refine ⟨x,L.slot_ext (fun E q => ?_)⟩
  obtain ⟨_,r,a,b⟩ := L.join k p q
  obtain ⟨v,hv⟩ := F.approx k r y
  rw [F.read _ _ _ q, inj (hx.trans (F.down k p r a hv).symm)]
  exact F.down k q r b hv

end Display
end Lens
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
