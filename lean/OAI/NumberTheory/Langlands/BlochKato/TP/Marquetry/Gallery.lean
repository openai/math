module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Canvas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Grain
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpokesCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.WarpProbe
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Canopy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Yard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Reader
/-! Paper from Canvas. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

abbrev drop (F : Warp R (Paint K)) {m n} (le : m ≤ n) (d) :
    Cloth (F.F n) ∅ d →ₗ[R] Cloth (F.F m) ∅ d :=
  ((F.slot ∅ d).down le).cycles 0

structure Reader (F : Warp R (Paint K)) (T : Tablet K R) where
  paper (n) : Paper (F.F n) (T.M n)
  range (n d) : LinearMap.range ((paper n).jot d) = T.X n d
  js (n) : (paper n).j = T.j n
  down {m n} (le : m ≤ n) (d x) :
    T.down le ((paper n).jot d x) = (paper m).jot d (drop F le _ x)

namespace Canvas

variable {A : Stage K} {p : ℕ} [Fact p.Prime] {T : Tablet K A.E.R}
  (C : Canvas A p T)

def copy (n d) : Cloth ((A.spools.warp p).F n) ∅ (rect d) →ₗ[A.E.R] T.M n :=
  (T.X n d).subtype ∘ₗ
    ((silk _ _).symm.trans (C.ink n d)).toLinearMap

theorem copy_silk (n d x) :
    C.copy n d (silk _ _ x) = (C.ink n d x).val :=
  congrArg (fun y => (C.ink n d y).val) ((silk _ _).symm_apply_apply x)

def paper (n) : Paper ((A.spools.warp p).F n) (T.M n) where
  jot := C.copy n
  j := T.j n
  inj d _ _ h :=
    ((silk _ _).symm.trans (C.ink n d)).injective (Subtype.ext h)

  stroke s d x := by
    obtain ⟨x,rfl⟩ := (silk _ _).surjective x
    rw [copy_silk]
    exact (C.stroke n s.ne s.nn s.cp d x).trans (trim_silk_zero _ s.ncut x).symm
  even h x := by
    obtain ⟨x,rfl⟩ := (silk _ _).surjective x
    rw [loosen_silk,copy_silk,copy_silk]
    exact (C.even n h _ _ rfl).symm

def reader : Reader (A.spools.warp p) T where
  paper := C.paper
  js n := rfl
  range n d := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := (silk _ _).surjective x
      exact (C.copy_silk n d x).symm ▸ (C.ink n d x).property
    · intro v h
      obtain ⟨x,e⟩ := (C.ink n d).surjective ⟨v,h⟩
      exact ⟨_,(C.copy_silk n d x).trans (congrArg Subtype.val e)⟩
  down {m n} le d x := by
    obtain ⟨x,rfl⟩ := (silk _ _).surjective x
    let y := ((A.spools.warp p).W (rect d)).down le x
    change T.down le (C.copy _ _ _) = C.copy m d (silk _ _ y)
    erw [copy_silk,copy_silk]
    exact C.down le d x

end Canvas

end Reader

section Sandwich
/-! Ink sandwich and meets. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

section
variable {F : Fabric R (Paint K)} {s : Set (Paint K)} {V : Type}

/-- Single meet step in reconstructing a section with prescribed values.
May have many admissible values (different representatives). -/
theorem cleave
    (P : V → ∀ d, Cloth F s (rect d) → Prop)
    (inc : ∀ v {d e} (h : d ≤ e) x, P v e (loosen F s (rect_le_rect.mpr h) x) ↔ P v d x)
    (uniq : ∀ v w d x y, P v d x → P w d y → x = y)
    (fin : s.Finite) (reg : F.Reg s) (firm : Firm F s) {a b d : Panel K}
    (crt : F.CRT (rect a) (rect b))
    {v w} (ha : ∃ x, P v (d+a) x) (hb : ∃ y, P w (d+b) y) :
    ∃ z, P v d z := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have l : d ≤ d+a := le_add_of_nonneg_right (rect_nonneg.mp crt.left)
  have r : d ≤ d+b := le_add_of_nonneg_right (rect_nonneg.mp crt.right)
  have q : d+a ≤ d+a+b := le_add_of_nonneg_right (rect_nonneg.mp crt.right)
  have p : d+b ≤ d+a+b := add_le_add_left l b
  have heq := uniq _ _ _ _ _ ((inc _ q _).mpr hx) ((inc _ p _).mpr hy)
  have mv := crt.mv fin reg (rect_le_rect.mpr l) (rect_le_rect.mpr r) (rect_le_rect.mpr q)
    (rect_le_rect.mpr p) (map_add ..) (map_add ..) (map_add ..)

  obtain ⟨z,hz,_⟩ := mv.glue (b := x.val) (c := y.val) (congrArg Subtype.val heq)
  let t := cycleLift _ (firm (plain_rect _) (plain_rect _) _) 0 x hz
  refine ⟨⟨z,t⟩,(inc _ l _).mp ?_⟩
  have eq : loosen F s (rect_le_rect.mpr l) ⟨z,t⟩ = x := Subtype.ext hz
  rwa [eq]

end

variable {F G H : Fabric R (Paint K)} {M : Ob R} [Fintype I]
  (A : Paper F M) (S : F.Spokes G I)

omit [Fintype I] in
theorem mem_tuples {p : Submodule R M} {v : I → M} :
    v ∈ tuples I p ↔ ∀ i, v i ∈ p := Submodule.mem_iInf _

namespace Lens

variable (L : Lens G H)

theorem meet (ok : L.OK) (cover : H.Covered) (d : Panel K) (i) (a b : Pole K) (disj : a ⊓ b = 0) :
    L.lath A S (d + Finsupp.single i a) ⊓ L.lath A S (d + Finsupp.single i b) ≤ L.lath A S d := by
  rintro v ⟨ha,hb⟩
  refine cleave (fun (_ : Unit) e x => L.ink A S _ x = v) ?_ ?_ Set.finite_empty
    (by intro c hc; cases hc) (firm_empty _) (a := Finsupp.single i a) (b := Finsupp.single i b)
    (cover i disj) (v := ()) (w := ()) ha hb
  · intro _ d e h x; rw [L.ink_even A S _ (plain_rect _) x]
  · exact fun _ _ _ _ _ h k => L.ink_inj A S ok (plain_rect _) (h.trans k.symm)

theorem upper (d) :
    L.lath A S d ≤ tuples I (LinearMap.range (A.jot (d + L.rad))) := by
  rintro v ⟨x,rfl⟩
  exact mem_tuples.mpr fun i => ⟨_,(L.ink_spec A S (L.fits d) x i).symm⟩

theorem lower (ok : L.OK) (d) :
    tuples I (LinearMap.range (A.jot (d - L.rad))) ≤ L.lath A S d := by
  intro v hv
  let a := d - L.rad
  let b := d + L.rad
  have hi (i : I) : ∃ x, A.jot a x = v i := mem_tuples.mp hv i
  choose X hX using hi
  obtain ⟨x,hx⟩ := (S.slot_cycles_bij ∅ (rect a) 0).2 X
  have hx' (i) : aisle S ∅ _ i x = X i := congrFun hx i
  have k : rect a + L.fee ≤ rect d := by
    rw [show L.fee = rect L.rad from L.eqn, ← map_add, sub_add_cancel]
  let y : Cloth H ∅ (rect d) := (((L.probe.veilAt ∅).map k).cycles 0 x)
  let le : a ≤ b := rect_le_rect.mp ((ok.earn k).trans (ok.earn (L.fits d)))
  have hy : L.gaze ∅ (L.fits d) y = loosen G ∅ (rect_le_rect.mpr le) x :=
    Subtype.ext (ok.pv_apply k _ x.val)
  refine ⟨y, funext fun i => ?_⟩
  rw [L.ink_spec A S (L.fits d),hy,aisle_up,A.even le,hx',hX]

end Lens

end Sandwich

section Bind
/-! Patch binding pass down. -/

open Function Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R I : Type} [Ring R]

open FIN

section

variable {H : Fabric R (Paint K)} {x : ℕ} {t : Season K}

theorem warm {d : Paint K} (c : Canopy H t {x}) (hot : t.Hot Set.univ d) :
    (H.slot ∅ d).Van 1 := by
  have h := c.boost.upper_marks (T := ∅) (p := 0) (by simp) ∅ (hot.subset (Set.subset_univ _))
  rw [marks_empty] at h
  exact h 1 (by simp)

theorem roomy_warm (J : Finset ℕ) (c : Canopy H t {x}) :
    ∃ k, ∀ d, Roomy J x k d → (H.slot ∅ (rect d)).Van 1 := by
  refine ⟨t.rug x - t.b x, fun d h => warm c ⟨0, ⟨le_rfl, fun _ _ => c.loom.ok.free⟩, ?_⟩⟩
  intro i _
  rw [Bed.w_rect, Bed.due_zero, c.pole]
  by_cases e : i = x
  · subst i; exact sub_le_iff_le_add'.mp h.2.2
  refine le_add_of_le_of_nonneg (c.rug i (by simpa using e)) ?_
  by_cases iJ : i ∈ J
  · exact h.2.1 i iJ
  · have : d i = 0 := Finsupp.notMem_support_iff.mp fun a => iJ (h.1 a)
    rw [this,map_zero]

end

variable {F G H : Warp R (Paint K)} {T : Tablet K R}
  [Fintype I] (B : Reader F T) (S : F.Spokes G I)
  {L : ∀ n, Lens (G.F n) (H.F n)}

theorem aisle_drop {m n} (le : m ≤ n) (d) (i x) :
    drop F le d (aisle (S.sp n) _ _ i x) =
      aisle (S.sp m) _ _ i (drop G le d x) :=
  Subtype.ext (S.pr_down _ _ le i x.val).symm

theorem ink_drop
    (sync : H.Sync G ∅ (fun n => (L n).peek ∅)) {m n} (le : m ≤ n)
    {d} (hd : Plain d) (x i) :
    T.down le ((L n).ink (B.paper n) (S.sp n) d x i) =
      (L m).ink (B.paper m) (S.sp m) d (drop H le d x) i := by
  obtain ⟨a,h,k⟩ := (((L n).ample hd).and ((L m).ample hd)).exists
  have eq : drop G le _ ((L n).gaze ∅ h x) = (L m).gaze ∅ k (drop H le _ x) :=
    Subtype.ext (sync le h k x.val)
  rw [Lens.ink_spec _ _ _ h,Lens.ink_spec _ _ _ k,B.down,aisle_drop,eq]

variable {p : ℕ} [Fact p.Prime]

structure Ream (p : ℕ) [Fact p.Prime] (x : ℕ) (G H : Warp R (Paint K))
    (L : ∀ n, Lens (G.F n) (H.F n)) : Prop where
  ok (n) : (L n).OK
  canopy (n) : ∃ t, Canopy (H.F n) t {x}
  flat : H.Flat p
  bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ n, (L n).rad = boost K x (primeHole p) (c*n)
  sync : H.Sync G ∅ (fun n => (L n).peek ∅)

theorem Ream.patch (J : Finset ℕ) {x : ℕ} (r : Ream p x G H L) :
    Patch T J p x (fun n => (L n).lath (B.paper n) (S.sp n)) where
  mono n := Lens.mono _ _ _
  sandwich := by
    obtain ⟨c,nc,h⟩ := r.bound
    refine ⟨c,nc,fun n d => ?_⟩
    dsimp only
    rw [← h n,← B.range,← B.range]
    exact ⟨(L n).lower _ _ (r.ok n) d,(L n).upper _ _ d⟩
  meet n := (L n).meet _ _ (r.ok n) (r.canopy n).choose_spec.loom.covered
  red le d v := by
    rintro ⟨x,rfl⟩
    exact ⟨_,(funext (ink_drop B S r.sync le (plain_rect d) x)).symm⟩
  lift := by
    obtain ⟨k,h⟩ := roomy_warm J (r.canopy 1).choose_spec
    refine ⟨k,?_⟩
    rintro m n le d room _ ⟨v,rfl⟩
    have f := r.flat.slot Set.finite_empty (by intro _ _ a; cases a) (rect d)
    have : Surjective (drop H le (rect d)) :=
      (f.cycles_flat 0 (h d room)).epi le
    obtain ⟨w,rfl⟩ := this v
    exact ⟨_,⟨w,rfl⟩,ink_drop B S r.sync le (plain_rect d) w⟩

end Bind

section Gallery
/-! Gallery data for manufacture. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

structure Gallery (Y : Yard A p I) (T : Tablet K A.E.R) where
  F : Warp A.E.R (Paint K)
  G : Warp A.E.R (Paint K)
  S : F.Spokes G I
  B : Reader F T
  L (x : ℕ) (l : Layer) (n) : Lens (G.F n) ((Y.warp x l).F n)
  P (n : ℕ) : GField
  Z (n) : (P n).G → Matrix I I ℤ

namespace Gallery

variable {Y : Yard A p I} {T : Tablet K A.E.R} (g : Gallery Y T)

def veneer (n) : Veneer K I (T.M n) where
  patch x l := (g.L x l n).lath (g.B.paper n) (g.S.sp n)
  field := g.P n
  table := g.Z n

structure Stock : Prop where
  planed (x : ↥Y.J) (l) : Ream p x g.G (Y.warp x l) (g.L x l)
  mirror (x : ↥Y.J) {l m} (s : Step l m) (n) :
    (g.L x l n).Mirror (g.L x m n) ((Y.lifting x l m).op n)

def Glass : Prop :=
  ∀ (x : ↥Y.J) n, (g.L x glass n).rad = 0

def Palette (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) : Prop :=
  ∀ n σ i j, PadicInt.toZModPow n (ρ σ i j) =
    (g.Z n ((g.P n).proj σ) i j : ZMod (p^n))

theorem seasoned (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (h : g.Stock)
    (v : g.Glass) (color : g.Palette ρ) :
    Seasoned T Y.J ρ g.veneer where
  patch x hx l := (h.planed ⟨x,hx⟩ l).patch g.B g.S Y.J
  step x hx _ _ s n d := (h.mirror ⟨x,hx⟩ s n).le _ _ d
  glass x hx n d := by
    have eq : (g.L x glass n).rad = 0 := v ⟨x,hx⟩ n
    have ok : (g.L x glass n).OK := (h.planed ⟨x,hx⟩ glass).ok n
    have l := (g.L x glass n).lower (g.B.paper n) (g.S.sp n) ok d
    have r := (g.L x glass n).upper (g.B.paper n) (g.S.sp n) d
    rw [eq,sub_zero,g.B.range] at l
    rw [eq,add_zero,g.B.range] at r
    exact le_antisymm r l
  color := color

end Gallery

end Gallery

section Stroke
/-! Vertex sections and pulses. -/

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Function

theorem rect_port (x d) : (rect (port K x d) : Paint K) = -drip K x d := by
  rw [port,Finsupp.single_neg,map_neg]
  rfl

theorem plain_port (x d) : Plain (-drip K x d) :=
  ⟨_,(rect_port x d).symm⟩

abbrev Yard.Section (Y : Yard A p I) (n x l d) :=
  ((Y.vertex x l).Γ d).X n

namespace Gallery

variable {Y : Yard A p I} {T : Tablet K A.E.R} (g : Gallery Y T)

variable (n : ℕ) (x : ↥Y.J) (l : Layer) (d : Holes)

def pen : Y.Section n x l d →ₗ[A.E.R] (I → T.M n) :=
  (g.L x l n).ink (g.B.paper n) (g.S.sp n) (-drip K x d)

theorem pen_range : LinearMap.range (g.pen n x l d) =
    etch (g.veneer n) x l d := by
  change LinearMap.range ((g.L x l n).ink _ _ (-drip K x d)) = _
  rw [← rect_port]
  rfl

theorem pen_mem (z) :
    g.pen n x l d z ∈ etch (g.veneer n) x l d := by
  rw [← g.pen_range n x]; exact ⟨z,rfl⟩

theorem pen_up {d e} (le : e ≤ d) (z) :
    g.pen n x l e (((Y.vertex x l).up le).Γ.f n z) = g.pen n x l d z :=
  (g.L x l n).ink_even (g.B.paper n) (g.S.sp n)
    ((Y.vertex x l).anti le) (plain_port x e) z

namespace Stock

variable {g}
variable (h : g.Stock)

include h in
theorem pen_inj : Injective (g.pen n x l d) :=
  (g.L x l n).ink_inj _ _ ((h.planed x l).ok n) (plain_port _ _)

include h in
theorem pen_step {l m} (s : Step l m) (z) :
    g.pen n x m d ((Y.lift x l m d).Γ.f n z) = g.pen n x l d z :=
  (h.mirror x s n).ink (g.B.paper n) (g.S.sp n) (plain_port _ _) z

def press : Y.Section n x l d ≃ₗ[A.E.R] etch (g.veneer n) x l d :=
  .ofBijective ((g.pen n x l d).codRestrict _ (g.pen_mem n x l d))
    ⟨fun _ _ e => h.pen_inj n x l d (congrArg Subtype.val e), fun y => by
      obtain ⟨y,p⟩ := y
      rw [← g.pen_range n x] at p
      obtain ⟨z,e⟩ := p
      exact ⟨z,Subtype.ext e⟩⟩

theorem press_val (z) : (h.press n x l d z).val = g.pen n x l d z := rfl

end Stock

end Gallery

end Stroke

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
