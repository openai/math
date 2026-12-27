module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Report
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Listeners
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Grade

/-!
# Dispatch from echoes into lattice ranks

Identifies the normalized signals with quotient sizes. Thus the
comparison theorem follows from the arithmetic gates, calibration,
and goodness of the Hodge fields (geometry).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World Door Sample Common.TruncPath Macro

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a) (q : b.J → Quill)

section

variable {S : World}

/-- Pointwise version of ink with an arbitrary (weight-dependent) node array. -/
def printPad (A : ℤ → S.Pad Span.core (Fin 2)) (u : Position b) :=
  (Pad.multi (fun i => A (b.w i))).turn (b.g u)

/-- Band view shifted down to calibration temperatures. -/
def copy (T : Tile) {α : Type} [Finite α] (x : S.Pad Span.core α) :=
  (x.view (fun _ => T.B)).shift (-Span.core.lo)

end

variable {v : Ultrafilter ℕ} {m : ℕ → ℕ}

abbrev dialOf (hm : Tendsto m v atTop) (ω : ℕ → Draw spine) :=
  dial v m hm (fun n => (ω n).ambient)

variable {e : Macro ℕ}

def pen (W : Canvas e) (n : ℕ) (j : ℤ) : (e.s n).Pad Span.core (Fin 2) :=
  (W j (-j)).p n

variable {hm : Tendsto m v atTop} {ω : ℕ → Draw spine}

def music (l r : ℕ) (W : Canvas (dialOf hm ω)) (n : ℕ) (u : Position b) :
    Pitch b (tiles l r m n) (ω n) :=
  copy _ (printPad b (pen W n) u)

/-- Input from Hodge geometry. Disk shrinkage fixed from grid tameness. -/
def CanPlay : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a) (q : b.J → Quill)
    {v : Ultrafilter ℕ} {m : ℕ → ℕ} (hm : Tendsto m v atTop)
    (ω : ℕ → Draw spine) {N : ℤ}, (∀ i, b.w i ∈ Set.Icc (-N) N) →
    ∀ {l r : ℕ}, resolution N ≤ l → resolution N ≤ r →
    ∀ {c β C : ℝ}, 0 < c → 0 < β →
    ∀ {W : Canvas (dialOf hm ω)}, Painted N C W →
    Harmonious v q c β (C+2) (music b l r W)

/-! ## Rank from signal -/

section

variable {I : Type} {e : Macro I} {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]

private lemma rank_signal {x : e.Obj X} {a b : ℝ} {p : e.Flock X}
    (h : (x.shift (-a)).Rep p) (d : ∀ i, X i ≃+ X i) (H : Subwire X) :
    x.rank a b (fun i => (H i).map (d i)) = x.size a b +
      (b-a)⁻¹ • e.scale (fun i =>
        ((d i).symm.toEquiv ◂ₛ p i).h (QuotientAddGroup.mk' (H i))) := by
  let f : Wire X H.Quo := fun i => (H.quo i).comp (d i).symm.toAddMonoidHom
  have surj (i) : Function.Surjective (f i) :=
    (QuotientAddGroup.mk'_surjective _).comp (d i).symm.surjective
  have hf : e.Surj f := Eventually.of_forall surj
  have ker : f.ker = fun i => (H i).map (d i) := by
    ext i z
    change QuotientAddGroup.mk' _ ((d i).symm z) = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
    exact ⟨fun h => ⟨_,h,(d i).apply_symm_apply _⟩,
      by rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  let F (i) : Flag (X i) (H.Quo i) (f.ker.Sub i) :=
    Flag.ofExact _ _ (f i).ker.subtype_injective (surj i)
      (fun z => ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by rintro ⟨v,rfl⟩; exact v.property⟩)
  have rep : ((x.shift (-a)).out f).Rep (fun i => (p i).head (F i).e) :=
    h.head f.ker.Sub (Eventually.of_forall (fun i => ⟨F i,rfl,rfl⟩))
  have hi (i) : ((p i).head (F i).e).len =
      -((d i).symm.toEquiv ◂ₛ p i).h (QuotientAddGroup.mk' (H i)) := by
    rw [Sky.len_head,Sky.h_perm]
    simp only [Flag.fst]
    rfl
  have k := rep.len
  rw [Obj.out_shift _ hf, Obj.len_shift, neg_smul, ←sub_eq_add_neg] at k
  simp_rw [hi] at k
  rw [←ker, Obj.rank_ker _ _ _ hf, Obj.size, Obj.size, k, Macro.scale_neg, smul_neg,
    sub_neg_eq_add]

private lemma rank_signal' {x : e.Obj X} {a b : ℝ} {p : e.Flock X}
    (h : (x.shift (-a)).Rep p) (d : ∀ i, X i ≃+ X i) (H : Subwire X) :
    x.rank a b (fun i => (H i).map (d i)) =
      (b-a)⁻¹ • e.scale (fun i =>
        ((d i).symm.toEquiv ◂ₛ p i).h (QuotientAddGroup.mk' (H i))) -
      (b-a)⁻¹ • e.scale (fun i =>
        ((d i).symm.toEquiv ◂ₛ p i).h (QuotientAddGroup.mk' ⊥)) := by
  rw [←sub_zero (x.rank ..), ←x.rank_bot a b]
  have hbot : (⊥ : Subwire X) = fun i => (⊥ : AddSubgroup (X i)).map (d i) :=
    funext fun _ => (AddSubgroup.map_bot _).symm
  rw [hbot, rank_signal h d H, rank_signal h d (fun _ => ⊥), add_sub_add_left_eq_sub]

end

variable {b} {l r : ℕ}

private lemma imprint_signal (W : Canvas (dialOf hm ω))
    (w : ℕ → ℂ × ℤ) (g : ℕ → L.G) (H : Test b (tiles l r m)) :
    imprint b q (tiles l r m) W (fun n => (w n).1) (fun n => (w n).2) g H =
      Span.core.width⁻¹ • Dim.mk (dialOf hm ω).full.u (fun j =>
        compareAt q (music b l r W j.1) (g j.1) (H j.1) (w j.1)) -
      Span.core.width⁻¹ • Dim.mk (dialOf hm ω).full.u (fun j =>
        compareAt q (music b l r W j.1) (g j.1) ⊥ (w j.1)) := by
  let x := ink b W (fun n => b.points q (w n).1)
  exact rank_signal'
    ((x.rep_restrict (fun n _ => (tiles l r m n).B)).shift (-Span.core.lo))
    (fun j => move b _ (w j.1).2 (g j.1))
    (fun j => H j.1)

/-- Comparison from arithmetic, calibration and geometry. -/
theorem dispatch (forge : CanForge) (play : CanPlay) : CanCompare := by
  intro L t a b q
  obtain ⟨U₀,hU⟩ := forge b q
  use U₀
  intro U hu N _ hw C hC l r hl hr c β hc hb
  have hN : 1 ≤ resolution N := by unfold resolution; omega
  have hf : Forge q U l r c β (C+2) :=
    (hU l r (hN.trans hl) (hN.trans hr) c β hc hb (C+2) (by linarith)).mono hu le_rfl
  obtain ⟨ξ,hξ,hf⟩ := hf.play
  refine ⟨ξ,hξ,?_⟩
  intro v m hm _ I J _ _ x H
  let tests : Option J → Test b (tiles l r m) :=
    fun j => j.elim (fun _ => ⊥) H
  obtain ⟨ω,g,hg,hf⟩ := hf hm x tests
  refine ⟨fun i n => (ω i n).ambient,g,fun i n => ⟨hg i n,reduced_inv (hg i n)⟩,?_⟩
  change ∀ W : (i : I) → Canvas (dialOf hm (ω i)), _
  intro W hW
  obtain ⟨w,hw⟩ := hf _ (fun i => play b q hm (ω i) hw hl hr hc hb.1 (hW i))
  refine ⟨fun i n => (w i n).1,fun i n => (w i n).2,hw.phase,?_⟩
  intro i i' j
  refine (imprint_signal q (W i) (w i) (fun n => g i n) (H j)).trans (Eq.trans ?_
    (imprint_signal q (W i') (w i') (fun n => g i' n) (H j)).symm)
  let e := dialOf hm (ω i)
  let f i h n := compareAt q (music b l r (W i) n) (g i n) (tests h n) (w i n)
  have agree (h : Option J) :
      Dim.mk e.full.u (fun k => f i h k.1) = Dim.mk e.full.u (fun k => f i' h k.1) :=
    Dim.mk_eq.mpr ((e.tendsto_fst (fun n => f i h n - f i' h n) _).mpr (hw.agrees i i' h))
  exact congrArg₂ (fun x y : Dim e.full.u => Span.core.width⁻¹ • x - Span.core.width⁻¹ • y)
    (agree (some j)) (agree none)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
