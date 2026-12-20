module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Plot
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
import OAI.NumberTheory.BSD.RADCOM.C07.A.PairedBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.RectBasic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Exact
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Hull

/-!
# Events on plots

Detection follows from rectangle detection by the generation
theorem. We get the diagonal pattern. Thus lexicality and tail
flatness for the closure. We also give lattice and restriction laws,
using uniqueness by lexicality on the full domain and uniqueness
of even stable extensions on the tail.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.VMark.Paint.Plot

open Sheet Pen HMat Cones

variable {Λ : Type} {T : Tower} {C : Sheet} [C.Linear KB]
variable {y z : Finset ℕ} {ℓ : C.LocLen} {c : ℝ} {m : Pairing Λ}
  {F : Box → Pen T C} {ρ : Box → Box → HMat ℕ → C.Arr}
  {n : Box → HMat ℕ → Net Λ C.Cut}
variable {A B : Box} {D E : HMat ℕ} {e f : Event} {r : Grant Λ}
variable (p : Plot y z ℓ c m F ρ n)
include p

private theorem rectangle (hr : r.Valid B m.s) :
    (r.toRect m m.s).Valid B (y.disjSum z) :=
  hr.toRect (sh := shape y z 0) p.pairs (Finset.Subset.refl _)

private theorem inside (hd : D.DP (y ∪ z)) (he : e.Valid B m.s) :
    (n B D).event B m e ≤ ((F B).obj D).full :=
  p.hi hd B ▸ ((p.law hd B).event_mem he).2

private theorem contains (hd : D.DP (y ∪ z)) (he : e.Valid B m.s)
    (hr : e.Generator B m.s r) :
    (n B D).event B m e ≤ (n B D).anyRect (r.toRect m m.s) := by
  rw [Net.anyRect_toRect p.pairs (Finset.Subset.refl _)]
  exact (p.law hd B).event_le_rect (Finset.Subset.refl _) he hr

variable [Infinite Λ] [PairedThm.{0,1}]

private theorem generate (hd : D.DP (y ∪ z)) (he : e.Valid B m.s)
    {u} (hu : u ≤ ((F B).obj D).full)
    (h : ∀ r : Grant Λ, e.Generator B m.s r → u ≤ (n B D).anyRect (r.toRect m m.s)) :
    u ≤ (n B D).event B m e := by
  refine (p.law hd B).le_event (Finset.Subset.refl _) he (by rwa [p.hi hd]) ?_
  intro r hr
  rw [← Net.anyRect_toRect p.pairs (Finset.Subset.refl _)]
  exact h r hr

theorem rank (hd : D.DP (y ∪ z)) (he : e.Valid B m.s) :
    ℓ.obj ((F B).obj D) - ℓ ((n B D).event B m e) =
      (c * ∏ j ∈ y ∪ z, D.diagonal j) * B.cell.integral (e.frac (ceiling m D)) := by
  have eq : e.frac ((shape y z D).cap m) = e.frac (ceiling m D) := by
    funext x
    apply he.frac_congr
    intro i hi
    simp [Shape.cap, shape, Shape.diag, diagonal_diagOn, ceiling, p.pairs.left hi,
      p.pairs.right _ hi]
  rw [LocLen.obj, ← p.hi hd, (p.law hd B).paired.event_rank he, eq]

theorem event (he : e.Valid B m.s) :
    Pattern (y ∪ z) (F B) ℓ (e.Legal B m) (fun D => (n B D).event B m e) where
  pd := p.pd B
  loc := p.loc B
  valid := he.pdOpen_legal p.pairs.union
  legal := event_nonempty p.pairs he
  separate := separate_event p.disj p.pairs he c fun _ hd => p.rank hd he
  le hd := p.inside hd he
  axis hd hi hq ha :=
    p.generate (hd.step hi hq.le) he (by wt) (fun _ hr =>
      (Arr.map_mono _ (p.contains hd he hr)).trans
        ((p.rect (p.rectangle hr.1)).axis hd hi hq ha))
  detect {D i a b} hd hi hp := by
    have hd' : (D + diagId {i}).DP (y ∪ z) := by simpa using hd.step hi zero_le_one
    apply p.generate hd he (inf_le_left.trans (by wt))
    intro r hr
    have h := p.contains hd' he hr
    exact (inf_le_inf (Arr.comap_mono _ h) (Arr.comap_mono _ h)).trans
      ((p.rect (p.rectangle hr.1)).detect hd hi hp)

/-! ## Subbox restriction -/

private theorem pull (hd : D.DP (y ∪ z)) (he : e.Valid B m.s)
    (hab : A ≤ B) (he' : e.Valid A m.s) :
    (ρ B A D).comap ((n A D).event A m e) =
      (n B D).event B m (.inf e (Event.box A)) := by
  have on := p.on_res hab hd
  have h := Event.valid_inf.mpr ⟨he, Event.valid_box.mpr hab⟩
  apply le_antisymm
  · apply p.generate hd h (by wt)
    intro r hr
    have hr' : e.Generator A m.s r := ⟨{ hr.1 with sub := hr.2.2 }, hr.2.1⟩
    rw [← p.comap_rect hd hab (p.rectangle hr'.1)]
    exact Arr.comap_mono _ (p.contains hd he' hr')
  · have le := on.src.symm ▸ p.inside hd h
    rw [← Arr.map_le_iff_le_comap le]
    apply p.generate hd he' (by wt)
    intro r hr
    rw [Arr.map_le_iff_le_comap le, p.comap_rect hd hab (p.rectangle hr.1)]
    exact p.contains hd h ⟨{ hr.1 with sub := hr.1.sub.trans hab }, hr.2, hr.1.sub⟩

private theorem push (hd : D.DP (y ∪ z)) (he : e.Valid B m.s)
    (hab : A ≤ B) (he' : e.Valid A m.s) :
    (ρ B A D).map ((n B D).event B m e) = (n A D).event A m e := by
  have on := p.on_res hab hd
  have le := on.tgt.symm ▸ p.inside hd he'
  rw [← (p.epi hab D).map_comap le, p.pull hd he hab he',
    Net.event_inf, Net.event_box, p.box hd hab, Arr.map_sup, Arr.map_ker, sup_bot_eq]

omit p in
abbrev kernel (y z : Finset ℕ) (F : Box → Pen T C)
    (n : Box → HMat ℕ → Net Λ C.Cut) (m : Pairing Λ) (B : Box) (e : Event) :=
  (F B).closeCut (dpDom (y ∪ z)) (fun D => (n B D).event B m e)

local notation "K" => kernel y z F n m

variable [T.Laws]

theorem map (hd : D.DP (y ∪ z)) (he : e.Valid B m.s)
    (hab : A ≤ B) (he' : e.Valid A m.s) :
    (ρ B A D).map (K B e D) = K A e D := by
  unfold kernel
  rw [(p.event he).dp hd, (p.event he').dp hd, p.push hd he hab he']

variable [Laws] [C.Reg]

private theorem unique {x : HMat ℕ → C.Cut}
    (he : e.Valid B m.s) (hx : (F B).LexCut x)
    (h : ∀ ⦃D : HMat ℕ⦄, D.DP (y ∪ z) → x D = (n B D).event B m e)
    (hd : D.PD (y ∪ z)) :
    x D = K B e D :=
  hx.eq_cofinal (p.event he).lex (p.pd B).domain
    (diag_sub (p.pd B)) (diag_cofinal (p.pd B))
    (fun _ ha => (h ha).trans ((p.event he).dp ha).symm)
    ((p.pd B).mem hd)

theorem box_eq (hd : D.PD (y ∪ z)) (hab : A ≤ B) :
    K B (Event.box A) D = (ρ B A D).ker := by
  have sub : (F B).dom ⊆ (F A).dom := by rw [(p.pd B).dom, (p.pd A).dom]
  exact (p.unique (Event.valid_box.mpr hab)
    (((p.hom hab).left sub).lexCut_ker (p.pd A).lex.toSeparated sub)
    (fun _ ha => (p.box ha hab).symm) hd).symm

theorem comap (hd : D.PD (y ∪ z)) (he : e.Valid B m.s)
    (hab : A ≤ B) (he' : e.Valid A m.s) :
    (ρ B A D).comap (K A e D) = K B (.inf e (Event.box A)) D := by
  have sub : (F B).dom ⊆ (F A).dom := by rw [(p.pd B).dom, (p.pd A).dom]
  exact p.unique (Event.valid_inf.mpr ⟨he, Event.valid_box.mpr hab⟩)
    ((p.event he').lex.comap sub ((p.hom hab).left sub))
    (fun _ ha => (congrArg _ ((p.event he').dp ha)).trans (p.pull ha he hab he')) hd

/-! ## Lattice -/

variable [ℓ.Strict]

private theorem same {x x' : HMat ℕ → C.Cut} (he : e.Valid B m.s)
    (hx : Extending (y ∪ z) (F B) (fun D => (n B D).event B m e) x)
    (hd : D ∈ e.tail (y ∪ z) B m)
    (hs : (F B).Stable x')
    (h : ∀ ⦃D : HMat ℕ⦄, D.DP (y ∪ z) → x' D = (n B D).event B m e) :
    x D = x' D :=
  ((p.event he).agree hx hd).symm.trans
    ((p.event he).agree ⟨hs,fun ha => h ha⟩ hd)

theorem lattice_of_extending {u : Event → HMat ℕ → C.Cut}
    (hu : ∀ ⦃e : Event⦄, e.Valid B m.s →
      Extending (y ∪ z) (F B) (fun D => (n B D).event B m e) (u e))
    (ha : ∀ ⦃e f : Event⦄ ⦃D : HMat ℕ⦄, e.Valid B m.s → f.Valid B m.s →
      e.Implies f → D.PD (y ∪ z) → u f D ≤ u e D) :
    TailLattice (y ∪ z) B m (F B).full u where
  anti h k hl hd := ha h k hl hd
  sup h k hd :=
    let v := Event.valid_sup.mpr ⟨h,k⟩
    p.same v (hu v) hd ((hu h).stable.inf (hu k).stable)
      (fun _ hD => by rw [Pi.inf_apply, (hu h).dp hD, (hu k).dp hD, Net.event_sup])
  inf h k hd :=
    let v := Event.valid_inf.mpr ⟨h,k⟩
    p.same v (hu v) hd ((hu h).stable.sup (hu k).stable)
      (fun _ hD => by rw [Pi.sup_apply, (hu h).dp hD, (hu k).dp hD, Net.event_inf])
  top hd := by
    obtain ⟨_,hx,l⟩ := hd.exists_dp_le
    exact p.same Event.valid_top (hu Event.valid_top)
      ⟨hd.width, _, ⟨hx, Event.legal_top⟩,l⟩
      (F B).stable_bot (fun _ h => by rw [Net.event_top, (p.law h B).grid.root, p.lo h]; rfl)
  bot hd := by
    obtain ⟨_,hx,l⟩ := hd.exists_dp_le
    exact p.same Event.valid_bot (hu Event.valid_bot)
      ⟨hd.width, _, ⟨hx, Event.legal_bot⟩,l⟩
      (F B).stable_full (fun _ h => (p.hi h B).symm)

theorem lattice (B) :
    TailLattice (y ∪ z) B m (F B).full (K B) := by
  apply p.lattice_of_extending (fun _ he => (p.event he).extending)
  intro e f D he hf himp hd
  exact (p.event hf).lex.toStable.le_cofinal (p.event he).lex (p.pd B).domain
    (diag_sub (p.pd B)) (diag_cofinal (p.pd B))
    (fun _ ha => by
      rw [(p.event hf).dp ha, (p.event he).dp ha]
      exact (p.law ha B).event_le_of_implies hf he himp)
    D ((p.pd B).mem hd)

end OAI.NumberTheory.BSD.RADCOM.VMark.Paint.Plot
