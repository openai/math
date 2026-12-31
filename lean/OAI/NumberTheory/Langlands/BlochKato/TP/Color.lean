module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Label

/-!
# Colors

An elementary version of pulses (RAD in TP) independent of entropy.
Given an ambient ring R and noise subring Q (quiet), a color is a label
modulo the subgroup through Q. We allow any abelian coefficient group.
Change of coefficients is exact and respects sensors (other subrings
containing Q).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {α β γ G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

namespace Label

/-- All values are detectable in this subring. -/
@[expose] def Meas (A : Subring R) (x : Label R α) : Prop := ∀ a, cell x a ∈ A

variable {A B : Subring R} {x : Label R α} {y : Label R β}

theorem Meas.mono (hx : Meas A x) (h : A ≤ B) : Meas B x :=
  fun a => h (hx a)

theorem Meas.pair (hx : Meas A x) (hy : Meas A y) : Meas A (map₂ Prod.mk x y) := by
  rintro ⟨a,b⟩
  rw [pair_cell]
  exact A.mul_mem (hx _) (hy _)

theorem Meas.lookup_mem (hx : Meas A x) {f : α → R} (hf : ∀ a, f a ∈ A) :
    lookup R (x.map f) ∈ A := by
  rw [lookup_map x f (s := x.range_finite.toFinset) (by simp)]
  exact sum_mem fun a _ => A.mul_mem (hx _) (hf a)

theorem Meas.map (hx : Meas A x) (f : α → β) : Meas A (x.map f) := by
  classical
  intro b
  rw [cell_lookup]
  exact hx.lookup_mem (f := fun a => if f a = b then 1 else 0) (by intro a; split <;> simp)

theorem Meas.map₂ (hx : Meas A x) (hy : Meas A y) (f : α → β → γ) :
    Meas A (map₂ f x y) :=
  (hx.pair hy).map (fun t => f t.1 t.2)

theorem meas_const (A : Subring R) (a : α) : Meas A (const R a) := by
  classical
  intro b
  rw [cell_lookup]
  change lookup R (const R (if a = b then 1 else 0)) ∈ A
  rw [lookup_const]
  split <;> simp

theorem meas_zero (A : Subring R) [Zero α] : Meas A (0 : Label R α) :=
  meas_const A _

theorem Meas.add [Add α] {w : Label R α} (hx : Meas A x) (hw : Meas A w) :
    Meas A (x+w) :=
  hx.map₂ hw _

theorem Meas.sub [Sub α] {w : Label R α} (hx : Meas A x) (hw : Meas A w) :
    Meas A (x-w) :=
  hx.map₂ hw _

theorem Meas.neg [Neg α] (hx : Meas A x) : Meas A (-x) :=
  hx.map _

theorem meas_map_iff [Nonempty α] {f : α → β} (h : Function.Injective f) :
    Meas A (x.map f) ↔ Meas A x := by
  obtain ⟨g,hg⟩ := h.hasLeftInverse
  refine ⟨fun hx => ?_, fun hx => hx.map f⟩
  have : (x.map f).map g = x := LocallyConstant.ext fun _ => hg _
  exact this ▸ hx.map g

theorem meas_push (f : R →+* S) (A' : Subring S) :
    Meas A' (push f x) ↔ Meas (A'.comap f) x := by
  simp only [Meas, cell_push, Subring.mem_comap]

/-- Labels measurable in a given subring form an additive subgroup. -/
@[expose] def measurable (A : Subring R) (G : Type*) [AddCommGroup G] :
    AddSubgroup (Label R G) where
  carrier := {x | Meas A x}
  zero_mem' := meas_zero A
  add_mem' := Meas.add
  neg_mem' := Meas.neg

end Label

/-- The quotient by quiet labels. -/
def Color (Q : Subring R) (G : Type*) [AddCommGroup G] : Type _ :=
  Label R G ⧸ Label.measurable Q G

namespace Color

open Label

variable (Q : Subring R)

instance : AddCommGroup (Color Q G) :=
  inferInstanceAs (AddCommGroup (Label R G ⧸ Label.measurable Q G))

/-- Class of a label. -/
def of : Label R G →+ Color Q G :=
  QuotientAddGroup.mk' _

theorem of_surjective : Function.Surjective (of (G := G) Q) :=
  QuotientAddGroup.mk'_surjective _

variable {Q} {x y : Label R G}

@[simp] theorem of_eq_zero : of Q x = 0 ↔ Meas Q x :=
  QuotientAddGroup.eq_zero_iff x

theorem of_eq : of Q x = of Q y ↔ Meas Q (x-y) := by
  rw [← sub_eq_zero, ← map_sub, of_eq_zero]

variable (Q)

/-- Change of coefficients. -/
def map (f : G →+ H) : Color Q G →+ Color Q H :=
  QuotientAddGroup.map _ _ (LocallyConstant.mapAddMonoidHom f)
    fun _ hx => Meas.map hx f

@[simp] theorem map_of (f : G →+ H) (x : Label R G) :
    map Q f (of Q x) = of Q (x.map f) :=
  QuotientAddGroup.map_mk' ..

theorem map_comp (f : G →+ H) (g : H →+ K) :
    map Q (g.comp f) = (map Q g).comp (map Q f) := by
  ext z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  simp only [AddMonoidHom.comp_apply, map_of]
  rfl

@[simp] theorem map_id : map Q (AddMonoidHom.id G) = .id _ := by
  ext z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  rw [map_of]
  rfl

/-- `map` is additive. -/
@[expose] def mapHom : (G →+ H) →+ (Color Q G →+ Color Q H) where
  toFun := map Q
  map_zero' := by
    ext z
    obtain ⟨x,rfl⟩ := of_surjective Q z
    rw [map_of]
    exact (of Q).map_zero
  map_add' f g := by
    ext z
    obtain ⟨x,rfl⟩ := of_surjective Q z
    rw [AddMonoidHom.add_apply, map_of, map_of, map_of, ← map_add]
    rfl

theorem map_injective (f : G →+ H) (hf : Function.Injective f) :
    Function.Injective (map Q f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  rw [map_of, of_eq_zero, of_eq_zero, meas_map_iff hf]
  exact id

theorem map_surjective (f : G →+ H) (hf : Function.Surjective f) :
    Function.Surjective (map Q f) := by
  obtain ⟨g,hg⟩ := hf.hasRightInverse
  intro z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  refine ⟨of Q (x.map g), ?_⟩
  rw [map_of]
  exact congrArg (of Q) (LocallyConstant.ext fun _ => hg _)

/-- Colors through a sensor. -/
def part (A : Subring R) (G : Type*) [AddCommGroup G] : AddSubgroup (Color Q G) :=
  (Label.measurable A G).map (of Q)

variable {Q} {A B : Subring R}

theorem mem_part {z : Color Q G} :
    z ∈ part Q A G ↔ ∃ x, Meas A x ∧ of Q x = z :=
  Iff.rfl

theorem of_mem_part (h : Q ≤ A) :
    of Q x ∈ part Q A G ↔ Meas A x := by
  refine ⟨fun h' => ?_, fun hx => mem_part.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨y,hy,he⟩ := mem_part.mp h'
  simpa only [sub_add_cancel] using ((of_eq.mp he.symm).mono h).add hy

theorem part_mono (h : A ≤ B) : part Q A G ≤ part Q B G := by
  rintro z hz
  obtain ⟨x,hx,rfl⟩ := mem_part.mp hz
  exact mem_part.mpr ⟨x,hx.mono h,rfl⟩

@[simp] theorem part_top : part Q ⊤ G = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := of_surjective Q z
  exact mem_part.mpr ⟨x, fun _ => trivial,rfl⟩

@[simp] theorem part_self : part Q Q G = ⊥ := by
  apply bot_unique
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_part.mp hz
  exact of_eq_zero.mpr hx

theorem part_iInf {ι : Sort*} {F : ι → Subring R} (h : ∀ i, Q ≤ F i) :
    part Q (⨅ i, F i) G = ⨅ i, part Q (F i) G := by
  ext z
  obtain ⟨x,rfl⟩ := of_surjective Q z
  rw [AddSubgroup.mem_iInf, of_mem_part (le_iInf h)]
  simp_rw [of_mem_part (h _), Meas, Subring.mem_iInf]
  exact forall_comm

theorem map_mem_part {z : Color Q G} (f : G →+ H) (hz : z ∈ part Q A G) :
    map Q f z ∈ part Q A H := by
  obtain ⟨x,hx,rfl⟩ := mem_part.mp hz
  rw [map_of]
  exact mem_part.mpr ⟨_,hx.map f,rfl⟩

/-- If a color in `part Q A` is killed after pushing coefficients along `g`,
then it lifts through any `f` covering the kernel of `g`, still measured by A. -/
theorem lift_part (f : G →+ H) (g : H →+ K) (he : ∀ h, g h = 0 → h ∈ Set.range f)
    {z : Color Q H} (hz : z ∈ part Q A H) (h : map Q g z = 0) :
    ∃ w ∈ part Q A G, map Q f w = z := by
  -- First lift the quiet obstruction shadow in K by an arbitrary lookup.
  let s := Function.invFun g
  have hs (b : H) : g (s (g b)) = g b := Function.invFun_eq ⟨b,rfl⟩
  choose k hk using fun b => he (b - s (g b)) (by rw [map_sub, hs, sub_self])
  obtain ⟨x,hx,rfl⟩ := mem_part.mp hz
  rw [map_of, of_eq_zero] at h
  refine ⟨of Q (x.map k), mem_part.mpr ⟨_,hx.map k,rfl⟩, ?_⟩
  rw [map_of, show (x.map k).map f = x - (x.map g).map s from
    LocallyConstant.ext fun _ => hk _, map_sub, of_eq_zero.mpr (h.map s), sub_zero]

theorem map_exact (Q : Subring R) {f : G →+ H} {g : H →+ K}
    (h : Function.Exact f g) :
    Function.Exact (map Q f) (map Q g) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w,_,hw⟩ := lift_part (A := ⊤) f g (fun b => (h b).mp) (by simp) hz
    exact ⟨w,hw⟩
  · rintro ⟨w,rfl⟩
    have hz : g.comp f = 0 := AddMonoidHom.ext fun _ => (h _).mpr ⟨_,rfl⟩
    rw [← AddMonoidHom.comp_apply, ← map_comp, hz, show map Q (0:G →+ K) = 0
      from (mapHom Q).map_zero, AddMonoidHom.zero_apply]

variable {Q' : Subring S}

theorem prod_ext {x y : Color Q (G × H)}
    (h₁ : map Q (AddMonoidHom.fst G H) x = map Q (AddMonoidHom.fst G H) y)
    (h₂ : map Q (AddMonoidHom.snd G H) x = map Q (AddMonoidHom.snd G H) y) :
    x = y := by
  rw [← sub_eq_zero, ← map_sub] at h₁ h₂
  obtain ⟨l,hl⟩ := of_surjective Q (x - y)
  rw [← hl, map_of, of_eq_zero] at h₁ h₂
  rw [← sub_eq_zero, ← hl, of_eq_zero]
  exact h₁.pair h₂

/-- Transport along a quiet-compatible ring map. -/
def move (φ : R →+* S) (h : Q ≤ Q'.comap φ) :
    Color Q G →+ Color Q' G :=
  QuotientAddGroup.map _ _ {
    toFun := push φ
    map_zero' := rfl
    map_add' _ _ := rfl
  } fun _ hx => (meas_push φ Q').mpr (Meas.mono hx h)

@[simp] theorem move_of (φ : R →+* S) (h : Q ≤ Q'.comap φ) (x : Label R G) :
    move φ h (of Q x) = of Q' (push φ x) :=
  QuotientAddGroup.map_mk' ..

theorem move_map (φ : R →+* S) (h : Q ≤ Q'.comap φ) (f : G →+ H) (z : Color Q G) :
    move φ h (map Q f z) = map Q' f (move φ h z) := by
  obtain ⟨x,rfl⟩ := of_surjective Q z
  rw [map_of, move_of, move_of, map_of, push_map]

theorem move_mem_part (φ : R →+* S) (h : Q ≤ Q'.comap φ)
    {A' : Subring S} (h' : A ≤ A'.comap φ) {z : Color Q G} (hz : z ∈ part Q A G) :
    move φ h z ∈ part Q' A' G := by
  obtain ⟨x,hx,rfl⟩ := mem_part.mp hz
  rw [move_of]
  exact mem_part.mpr ⟨_,(meas_push ..).mpr (hx.mono h'),rfl⟩

end Color

end OAI.NumberTheory.Langlands.BlochKato.TP
