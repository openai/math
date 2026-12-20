module

public import OAI.NumberTheory.BSD.C04.Wall.GOp
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# One-shift descent and localization

An operator acts along an increment δ. Two operations:

* descend an intertwiner through a "restriction" r that is eventually
  surjective on each string along δ, if we kill its kernel there and
  the target operator is invertible;
* given cuts pulled back exactly by a shift and with eventually constant
  quotient lengths, build r to an object with invertible shift.

Both use the same backward construction: if each index can reach
a good index after finitely many steps, define data (subject to an
edge constraint) by induction on distance.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open Function

namespace OAI.NumberTheory.BSD.GOp

variable {I : Type*} [AddCommGroup I]

/-- `P` holds arbitrarily far along each forward shift string. -/
def Often (δ : I) (P : I → Prop) : Prop :=
  ∀ i, ∃ n : ℕ, P (i + n • δ)

theorem Often.backward {δ : I} {P : I → Prop} (hp : Often δ P) (Q : I → Prop)
    (start : ∀ i, P i → Q i)
    (step : ∀ i j, i + δ = j → Q j → Q i) (i) : Q i := by
  obtain ⟨n,hn⟩ := hp i
  induction n generalizing i with
  | zero => exact start i (by simpa using hn)
  | succ n ih =>
    exact step i _ rfl (ih _ (by simpa only [succ_nsmul', ← add_assoc] using hn))

/-- Construct coherent data. -/
theorem Often.construct {δ : I} {P : I → Prop} (hp : Often δ P) (X : I → Type*)
    (R : ∀ i j, X i → X j → Prop)
    (start : ∀ i, P i → ∃ x, ∀ y, R i (i + δ) x y)
    (step : ∀ i y, ∃ x, R i (i + δ) x y) :
    ∃ x : ∀ i, X i, ∀ i j, i + δ = j → R i j (x i) (x j) := by
  classical
  choose a ha using start
  choose s hs using step
  let m (i : I) := Nat.find (hp i)
  have dec (i) (hi : ¬ P i) : m (i + δ) < m i := by
    have hm : P (i + m i • δ) := Nat.find_spec (hp i)
    cases e : m i with
    | zero => exact (hi (by simpa [e] using hm)).elim
    | succ n =>
      rw [e, succ_nsmul', ← add_assoc] at hm
      exact Nat.lt_succ_iff.mpr (Nat.find_min' (hp (i + δ)) hm)
  let w := (measure m).wf
  let x := w.fix (C := X) fun i t =>
    if h : P i then a i h else s i (t (i + δ) (dec i h))
  refine ⟨x, ?_⟩
  rintro i _ rfl
  have hx : x i = if h : P i then a i h else s i (x (i + δ)) :=
    WellFounded.fix_eq _ _ _
  rw [hx]
  split
  · exact ha i _ _
  · exact hs i _

section

variable {C : Stage} {A B D : C.Obj}

/-- Factor through an epi. -/
theorem factor_epi {r : A ⟶ₒ B} (hr : Surjective r)
    (f : A ⟶ₒ D) (hf : r.ker ≤ f.ker) :
    ∃ g : B ⟶ₒ D, g ∘ₒ r = f := by
  refine ⟨f.descend r.ker hf ∘ₒ (r.quotIso hr rfl).symm.hom, Hom.ext fun x => ?_⟩
  rw [Hom.comp_apply, Hom.comp_apply, Iso.hom_apply]
  nth_rw 1 [← r.quotIso_proj hr rfl x]
  rw [Iso.symm_apply_apply, Hom.descend_proj]

theorem epi_iff_vol [C.Strict] (r : A ⟶ₒ B) :
    Surjective r ↔ r.ker.quot.vol = B.vol := by
  rw [← Hom.range_eq_top, r.isoRange.vol_eq, Cut.vol_sub]
  exact ⟨fun h => h ▸ rfl, fun h => HeckeWeil.AR.eq_of_len_eq le_top h⟩

end

variable {C : Stage} {X Y Z : I → C.Obj}
  {a : GOp X X} {b : GOp Y Y} {c : GOp Z Z}

/-- Intertwining one operator. -/
abbrev Carries (f : GOp X Y) (a : GOp X X) (b : GOp Y Y) : Prop :=
  f ∘g a = b ∘g f

namespace Carries

theorem one (a : GOp X X) : Carries 1 a a := by simp [Carries]

theorem comp {f : GOp X Y} {g : GOp Y Z} (hg : g.Carries b c) (hf : f.Carries a b) :
    (g ∘g f).Carries a c := by
  unfold Carries at *
  rw [assoc, hf, ← assoc, hg, assoc]

theorem deg {f : GOp X Y} (hf : f.Carries a b) : a.deg = b.deg :=
  add_right_cancel <|
    show a.deg + f.deg = b.deg + f.deg from (congrArg GOp.deg hf).trans (add_comm f.deg b.deg)

theorem sq {f : GOp X Y} (hf : f.Carries a b) {i i' j j' : I}
    (hi : i + a.deg = i') (hj : j + a.deg = j') :
    f.run i' j' ∘ₒ a.run i i' = b.run j j' ∘ₒ f.run i j := by
  rw [← run_comp_right _ _ hi, hf, run_comp_left _ _ _ (show j + b.deg = j' by rw [← hf.deg,hj])]

end Carries

/-- Upgrade equality, given intertwining. -/
theorem eq_of_often {f g : GOp X Y} (hf : f.Carries a b) (hg : g.Carries a b)
    (hb : b.Mono) (he : f.deg = g.deg)
    (h : Often a.deg (fun i => ∀ j, f.run i j = g.run i j)) : f = g := by
  refine GOp.ext he ?_
  funext i j
  revert j
  refine h.backward (fun i => ∀ j, f.run i j = g.run i j) (fun _ => id) ?_ i
  intro i i' hi ih j
  have hj : j + b.deg = j + a.deg := by rw [hf.deg]
  refine (Hom.cancel_left (hb hj)).mp ?_
  rw [← hf.sq hi rfl, ← hg.sq hi rfl, ih]

theorem eq_of_comp {r : ∀ i, X i ⟶ₒ Y i} {g g' : GOp Y Z}
    (hg : g.Carries b c) (hg' : g'.Carries b c) (hc : c.Mono)
    (hr : Often b.deg (fun i => Surjective (r i)))
    (e : g ∘g lift r = g' ∘g lift r) :
    g = g' := by
  refine eq_of_often hg hg' hc (add_left_cancel (congrArg deg e)) ?_
  intro i
  obtain ⟨n, hn⟩ := hr i
  exact ⟨n, fun _ => (Hom.cancel_right hn).mp (by rw [← run_comp_lift, e, run_comp_lift])⟩

theorem carries_iff {f : GOp X Y} :
    f.Carries a b ↔ a.deg = b.deg ∧ ∀ i i', i + a.deg = i' →
      f.run i' (i' + f.deg) ∘ₒ a.run i i' =
      b.run (i + f.deg) (i' + f.deg) ∘ₒ f.run i (i + f.deg) := by
  refine ⟨fun h => ⟨h.deg, fun i i' e => h.sq e (by rw [add_right_comm, e])⟩, ?_⟩
  rintro ⟨h,hs⟩
  refine ext_on (by rw [deg_comp, deg_comp, h, add_comm]) ?_
  intro i k e
  rw [deg_comp, ← add_assoc] at e
  rw [← e, run_comp_right f a rfl, hs i _ rfl, run_comp_right b f rfl]

theorem carries_lift_iff {r : ∀ i, X i ⟶ₒ Y i} :
    (lift r).Carries a b ↔ a.deg = b.deg ∧ ∀ i j, i + a.deg = j →
      r j ∘ₒ a.run i j = b.run i j ∘ₒ r i := by
  rw [carries_iff]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j => ?_
  rw [deg_lift, add_zero, add_zero, run_lift, run_lift]

private theorem exists_of_source (d : I) (φ : ∀ i, X i ⟶ₒ Y (i + d)) :
    ∃ f : GOp X Y, f.deg = d ∧ ∀ i, f.run i (i + d) = φ i :=
  ⟨create d (fun i _ h => h ▸ φ i), rfl, fun _ => run_create _ _ rfl⟩

/-- Descend an intertwining operator. -/
theorem carries_desc {r : ∀ i, X i ⟶ₒ Y i} {f : GOp X Z}
    (hr : (lift r).Carries a b) (hf : f.Carries a c) (hc : c.Iso)
    (h : Often a.deg (fun i => Surjective (r i) ∧ (r i).ker ≤ f.ker i)) :
    ∃ g : GOp Y Z, g.deg = f.deg ∧ g.Carries b c ∧ g ∘g lift r = f := by
  let T (i) := {x : Y i ⟶ₒ Z (i + f.deg) // x ∘ₒ r i = f.run i (i + f.deg)}
  let k (i j) := c.run (i + f.deg) (j + f.deg)
  have hz {i j} (e : i + a.deg = j) (y : T j) :
      (y.val ∘ₒ b.run i j) ∘ₒ r i = k i j ∘ₒ f.run i (i + f.deg) := by
    rw [Hom.assoc, ← (carries_lift_iff.mp hr).2 i j e, ← Hom.assoc, y.property]
    exact (carries_iff.mp hf).2 i j e
  have hk {i j} (e : i + a.deg = j) : Bijective (k i j) :=
    hc.bijective (by rw [← hf.deg, add_right_comm, e])
  obtain ⟨x,hx⟩ := h.construct T
    (fun i j x y => y.val ∘ₒ b.run i j = k i j ∘ₒ x.val)
    (by
      rintro i ⟨hs,hk'⟩
      obtain ⟨u,hu⟩ := factor_epi hs (f.run i (i + f.deg)) hk'
      exact ⟨⟨u,hu⟩, fun y => (Hom.cancel_right hs).mp (by
        rw [hz rfl y, Hom.assoc, hu])⟩)
    (by
      intro i y
      let e : Z (i + f.deg) ≅ₒ Z ((i + a.deg) + f.deg) := ⟨_, hk rfl⟩
      refine ⟨⟨e.symm.hom ∘ₒ y.val ∘ₒ b.run _ _, ?_⟩, ?_⟩
      · rw [Hom.assoc, hz rfl y, ← Hom.assoc, e.symm_hom_comp, Hom.id_comp]
      · rw [← Hom.assoc, e.hom_symm_comp, Hom.id_comp])
  obtain ⟨g,hg,hrun⟩ := exists_of_source f.deg fun i => (x i).val
  refine ⟨g, hg, carries_iff.mpr ⟨hr.deg.symm.trans hf.deg, ?_⟩, ?_⟩
  · intro i j e
    rw [hg, hrun, hrun]
    exact hx i j (by rw [hr.deg,e])
  · refine ext_on (by simp [hg]) ?_
    intro i j e
    simp only [deg_comp, deg_lift, hg, zero_add] at e
    rw [← e, run_comp_lift, hrun, (x i).property]

/-! ## Localization -/

private structure Fiber (A : C.Obj) (u : A.Cut) (d : ℝ) where
  obj : C.Obj
  r : A ⟶ₒ obj
  vol : obj.vol = d
  ker : r.ker = u

/-- Extend to the eventual lengths. -/
theorem localize [C.Strict] (a : GOp X X)
    (u : ∀ i, (X i).Cut) (d : I → ℝ)
    (pull : ∀ {i j}, i + a.deg = j → (a.run i j).comap (u j) = u i)
    (const : ∀ {i j}, i + a.deg = j → d j = d i)
    (hit : Often a.deg (fun i => (u i).quot.vol = d i)) :
    ∃ (Y : I → C.Obj) (r : ∀ i, X i ⟶ₒ Y i) (b : GOp Y Y),
      (∀ i, (Y i).vol = d i) ∧ (∀ i, (r i).ker = u i) ∧
      (lift r).Carries a b ∧ b.Iso := by
  let T (i) := Fiber (X i) (u i) (d i)
  have hk {i j} (e : i + a.deg = j) (y : T j) :
      (y.r ∘ₒ a.run i j).ker = u i := by
    rw [Hom.ker_comp, y.ker, pull e]
  obtain ⟨t,ht⟩ := hit.construct T
      (fun i j x y => ∃ g : x.obj ≅ₒ y.obj, g.hom ∘ₒ x.r = y.r ∘ₒ a.run i j)
      (by
        intro i h
        refine ⟨⟨_, (u i).proj, h, (u i).ker_proj⟩, ?_⟩
        intro y
        have hsurj : Surjective (y.r ∘ₒ a.run i _) :=
          (epi_iff_vol _).mpr (by rw [hk rfl, h, y.vol, const rfl])
        exact ⟨Hom.quotIso _ hsurj (hk rfl _), Hom.ext (Hom.quotIso_proj _ hsurj (hk rfl _))⟩)
      (fun i y => ⟨⟨_, y.r ∘ₒ a.run i _, y.vol.trans (const rfl), hk rfl y⟩,
        .refl y.obj, rfl⟩)
  choose g hg using ht
  let b : GOp (fun i => (t i).obj) (fun i => (t i).obj) :=
    create a.deg fun i j e => (g i j e).hom
  have he {i j} (e : i + a.deg = j) : b.run i j = (g i j e).hom := run_create _ _ e
  exact ⟨_, _, b, fun i => (t i).vol, fun i => (t i).ker,
    carries_lift_iff.mpr ⟨rfl, fun i j e => by rw [he e]; exact (hg i j e).symm⟩,
    fun {_ _} e => by rw [he e]; exact (g _ _ e).injective,
    fun {_ _} e => by rw [he e]; exact (g _ _ e).surjective⟩

/-! ## Additional descent tools -/

theorem Often.mono {δ : I} {P Q : I → Prop} (hp : Often δ P)
    (h : ∀ i, P i → Q i) : Often δ Q := fun i =>
  (hp i).imp fun _ => h _

/-- Additive relation descends (does not require equal degrees). -/
theorem run_add_of_comp {r : ∀ i, X i ⟶ₒ Y i} {f g k : GOp Y Z}
    (hf : f.Carries b c) (hg : g.Carries b c) (hk : k.Carries b c)
    (hc : c.Mono) (hr : Often b.deg (fun i => Surjective (r i)))
    (h : ∀ i j, (k.run i j) ∘ₒ r i = (f.run i j + g.run i j) ∘ₒ r i)
    (i j) : k.run i j = f.run i j + g.run i j := by
  revert j
  refine hr.backward (fun i => ∀ j, k.run i j = f.run i j + g.run i j)
    (fun i hi j => (Hom.cancel_right hi).mp (h i j)) ?_ i
  intro i i' e ih j
  refine (Hom.cancel_left (hc (show j + c.deg = j + b.deg by rw [hf.deg]))).mp ?_
  rw [Hom.comp_add, ← hf.sq e rfl, ← hg.sq e rfl, ← hk.sq e rfl, ih, Hom.add_comp]

theorem run_zero_of_comp {r : ∀ i, X i ⟶ₒ Y i} {f : GOp Y Z}
    (hf : f.Carries b c) (hc : c.Mono)
    (hr : Often b.deg (fun i => Surjective (r i)))
    (h : ∀ i j, f.run i j ∘ₒ r i = 0) (i j) : f.run i j = 0 :=
  (left_eq_add.mp (run_add_of_comp hf hf hf hc hr (by intro i j; rw [Hom.add_comp, h, add_zero]) i j))

/-- Transfer joint surjectivity at a target index. -/
theorem Cover.carries {p q : GOp X X} {p' q' : GOp Y Y}
    {f : GOp X Y} {i j : I} (h : p.Cover q i)
    (hp : f.Carries p p') (hq : f.Carries q q')
    (he : Surjective (f.run i j)) :
    p'.Cover q' j := by
  apply top_le_iff.mp
  rw [← Hom.range_eq_top.mpr he, ← Hom.map_top, ← h, Hom.map_sup]
  exact sup_le_sup (range_sq hp i j) (range_sq hq i j)

theorem Carries.inv {f : GOp X Y} (hf : f.Carries a b) (h : f.Iso) :
    h.inv.Carries b a := by
  apply h.1.cancel
  rw [← assoc, h.comp_inv, one_comp, ← assoc, hf, assoc, h.comp_inv, comp_one]

theorem Cover.backward {p q : GOp X X} {p' q' : GOp Y Y}
    {f : GOp X Y} {i j : I} (h : p'.Cover q' j)
    (hp : f.Carries p p') (hq : f.Carries q q')
    (hf : f.Iso) (e : i + f.deg = j) :
    p.Cover q i :=
  h.carries (hp.inv hf) (hq.inv hf)
    (hf.inv_iso.2 (by rw [Iso.deg_inv, ← e, add_neg_cancel_right]))

end OAI.NumberTheory.BSD.GOp
