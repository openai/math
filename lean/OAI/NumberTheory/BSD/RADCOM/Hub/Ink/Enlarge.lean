module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Full
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pin

/-!
# Enlarging pages

Visibility is exactly sublinear growth (on a bundle, for suitable modulus).
One-step enlargement: given page R and extra names Y,
add arbitrary chosen bundles on the new names, and on every new host
specify visible cuts to add. Full enlargement of controlled size.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet
open Cardinal hiding mk

variable {X Y : Type 1} {W : Coh} [W.Core]

section Visibility
variable {A : W.C.Ob} {u : W.G.Cut}

theorem bot_sublinear (ha : W.Bundle A) (b) :
    Sublinear A ⊥ b := by
  intro ε hε t ht
  apply (ha.good.feasible.pinCost_le_neg ha.reg_bot t t).trans
  rw [ha.good.deg_bot,neg_zero]
  positivity

theorem exists_rate (v : W.Visible A u) :
    ∃ b, Sublinear A u b := by
  choose! x hx d using fun ε hε => v.exists_dist_lt (ε := ε) hε
  refine ⟨fun ε => ⌈-(W.D A).deg (x ε)⌉₊, fun ε hε t ht => ?_⟩
  exact (v.bundle.good.feasible.pinCost_le_d1 u t (hx ε hε)).trans
    (add_le_add (Nat.le_ceil _) (mul_le_mul_of_nonneg_left (d ε hε).le ht))

theorem visible (ha : W.Bundle A) {b} (h : Sublinear A u b) :
    W.Visible A u := by
  rw [visible_iff,Metric.mem_closure_iff]
  intro ε hε
  by_contra! e
  have f := ha.good.feasible
  obtain ⟨C,H⟩ := f.bdd
  obtain ⟨t,ht⟩ := exists_gt (max 0 (((b (ε/2) : ℝ) + C) / (ε/2)))
  obtain ⟨h0,hh⟩ := max_lt_iff.mp ht
  have hi : -C + t * ε ≤ _ :=
    f.le_pinCost_diag_iff (x := u) (t := t) |>.mpr fun x r =>
      add_le_add (neg_le_neg (H r)) (mul_le_mul_of_nonneg_left (e x r) h0.le)
  linarith [hi.trans (h _ (half_pos hε) t h0.le),
    (div_lt_iff₀ (half_pos hε)).mp hh]

public theorem Page.visible (R : Page W X) (x a) :
    W.Visible (R.A.bun x) (R.mark x a) := by
  cases a with
  | top => rw [R.top]; exact (R.A.bundle x).visible_full
  | bot => rw [R.bot]; exact (R.A.bundle x).visible_bot
  | slot i b => exact Ink.visible (R.A.bundle _) (R.growth x i b)

end Visibility

theorem slope_zero (W : Coh) [W.Core] : W.slope 0 = 0 :=
  (SLaw.mass_eq_zero _).mp ((W.bundle_zero.slope_mass).trans W.r_zero)

/-- Assign marks on slots from suggestions (ignore ill-fitted). -/
theorem fill {A : W.Anchors (Letter X)}
    (l : ∀ i, W.slope (A.val i) ∈ ({0,i.2} : Set SLaw))
    (suggest : Host X → X → Rate → W.G.Cut) :
    ∃ R : Page W X, R.A = A ∧
      ∀ x i b, Sublinear (A.bun x) (suggest x i b) b →
        R.mark x (.slot i b) = suggest x i b := by
  classical
  let mark (x) : Label X → W.G.Cut
    | .top => A.top x
    | .bot => ⊥
    | .slot i b => if Sublinear (A.bun x) (suggest x i b) b then suggest x i b else ⊥
  have g (x i b) : Sublinear (A.bun x) (mark x (.slot i b)) b := by
    dsimp [mark]
    split
    · assumption
    · exact bot_sublinear (A.bundle _) _
  refine ⟨⟨A,l,mark,?_,fun _ => rfl,fun _ => rfl,g⟩,rfl, fun _ _ _ h => ite_eq_left h⟩
  intro x a
  cases a with
  | top => exact le_rfl
  | bot => exact bot_le
  | slot i b => exact (visible (A.bundle _) (g x i b)).le

theorem blank : Nonempty (Page W X) :=
  (fill (A := ⟨fun _ => 0, fun _ => W.bundle_zero⟩)
    (fun _ => Or.inl (slope_zero W)) (fun _ _ _ => ⊥)).nonempty

namespace Page
variable (R : Page W X)

public theorem enlarge [Nonempty X] (u : Y → W.C.Ob) (b : ∀ i, W.Bundle (u i)) :
    ∃ A : W.Anchors (Letter (X ⊕ Y)),
      (∀ x : Host X, A.bun (rename Sum.inl x) = R.A.bun x) ∧
      (∀ j, ∃ y, A.bun y = u j) ∧
      ∀ g : Host (X ⊕ Y) → Y → W.G.Cut,
        ∃ S : Page W (X ⊕ Y), S.pull Sum.inl = R ∧ S.A = A ∧
          ∀ y j, W.Visible (A.bun y) (g y j) → g y j ∈ S.colors y := by
  classical
  let val : Letter (X ⊕ Y) → W.C.Ob
    | (.inl i,σ) => R.A.val (i,σ)
    | (.inr j,σ) => if W.slope (u j) = σ then u j else 0
  let A : W.Anchors (Letter (X ⊕ Y)) :=
    ⟨val, by
      rintro ⟨i | j,σ⟩
      · exact R.A.ok _
      · dsimp [val]; split
        · exact b _
        · exact W.bundle_zero⟩
  have l (i) : W.slope (A.val i) ∈ ({0,i.2} : Set SLaw) := by
    obtain ⟨i | j,σ⟩ := i
    · exact R.law (i,σ)
    · dsimp [A,val]; split
      · exact Or.inr ‹_›
      · exact Or.inl (slope_zero W)
  have ev (x) : A.bun (rename Sum.inl x) = R.A.bun x :=
    Log.Expr.eval_rename _ A.val _
  refine ⟨A,ev,fun j => ⟨.atom (.inr j,W.slope (u j)), ite_eq_left rfl⟩, fun g => ?_⟩
  let f : X ⊕ Y → X := Sum.elim id (fun _ => Classical.ofNonempty)
  let suggest (y) : X ⊕ Y → Rate → W.G.Cut
    | .inl i => fun c => R.mark (rename f y) (.slot i c)
    | .inr j => fun _ => g y j
  obtain ⟨S,e,k⟩ := fill l suggest
  have val_eq : (S.pull Sum.inl).A.val = R.A.val := by
    change S.A.val ∘ _ = _
    rw [e]; rfl
  refine ⟨S, ext val_eq ?_, e, fun y j v => ?_⟩
  · funext x a
    cases a with
    | top =>
      rw [pull_mark,label,S.top,e,R.top]
      exact congrArg (fun a => (W.η.ob a).full) (ev x)
    | bot => rw [bot,bot]
    | slot i c =>
      have m : suggest (rename Sum.inl x) (.inl i) c = R.mark x (.slot i c) := by
        simp [suggest, show f ∘ Sum.inl = id from rfl]
      rw [pull_mark,label,k,m]
      rw [m,ev]
      exact R.growth x i c
  · obtain ⟨c,hc⟩ := exists_rate v
    exact ⟨_,k y (.inr j) c hc⟩

private theorem decode {T : Type 1} (h : #T ≤ #Y) (t : T) :
    ∃ f : Y → T, Function.Surjective f := by
  have : Nonempty T := ⟨t⟩
  obtain ⟨e⟩ := h
  obtain ⟨f,hf⟩ := e.injective.hasLeftInverse
  exact ⟨f,hf.surjective⟩

public theorem enlarge_full [Nonempty X] [W.Dense] (wt : W.Weight #Y) :
    ∃ S : Page W (X ⊕ Y), S.pull Sum.inl = R ∧ S.Full := by
  obtain ⟨s,n,b,r⟩ := wt.bundle
  obtain ⟨a,h,_⟩ := r _ W.bundle_zero
  obtain ⟨u,hu⟩ := decode n ⟨a,h⟩
  obtain ⟨A,_,e,k⟩ := R.enlarge (fun j => u j) (fun _ => b _ (u _).2)
  choose g hg using fun y =>
    decode (wt.cut _ (A.bundle y)) ⟨_,Set.mem_Iic.mpr le_rfl⟩
  obtain ⟨S,o,rfl,c⟩ := k (fun y j => g y j)
  refine ⟨S,o,⟨?_,?_⟩⟩
  · intro B hB
    obtain ⟨C,m,f,hf,i⟩ := r _ hB
    obtain ⟨j,t⟩ := hu ⟨C,m⟩
    obtain ⟨y,p⟩ := e j
    exact ⟨y,f.inv, by rw [p,t]; wt, i.inv⟩
  · intro y U l
    obtain ⟨j,t⟩ := hg y ⟨U,l⟩
    have : (g y j).1 = U := congrArg _ t
    exact this ▸ c y j (Dense.visible ⟨S.A.bundle y,(g y j).2⟩)

public theorem seed (W : Coh) [W.Core] [W.Dense] :
    ∃ (X : Type 1) (_ : Nonempty X) (R : Page W X), R.Full := by
  let Y := W.C.Ob ⊕ W.G.Cut
  have wt : W.Weight #Y :=
    { bundle := ⟨{A | W.Bundle A},
        (mk_subtype_le _).trans (mk_le_of_injective Sum.inl_injective),
        fun _ => id, fun A h => ⟨A,h,A.id,by wt,by wt⟩⟩
      cut := fun _ _ => (mk_subtype_le _).trans (mk_le_of_injective Sum.inr_injective) }
  obtain ⟨R⟩ := blank (X := PUnit) (W := W)
  obtain ⟨S,_,h⟩ := R.enlarge_full wt
  exact ⟨_,inferInstance,S,h⟩

end Page
end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
