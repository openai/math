module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Defs
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivBasic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective

/-!
# Transporting the variational inequality along a cut lift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.DualVar
open OAI.NumberTheory.HeckeWeil.AR

variable {L M : Type*} [ValLat L] [OrderBot L] [TopologicalSpace L] [Lattice M] [Len M]

/-- Lift regular cuts to another presentation, preserving relative degrees. -/
structure VarLift (f : L → M) (d : Deg L ℝ) (D : Deg M ℝ) : Prop where
  weak : d.Weak
  reg : ∀ ⦃x⦄, d.Reg x → D.Reg (f x)
  surj : ∀ ⦃y⦄, D.Reg y → ∃ x, d.Reg x ∧ f x = y
  inf : ∀ ⦃x y⦄, d.Reg x → d.Reg y → f (x ⊓ y) = f x ⊓ f y
  sup : ∀ ⦃x y⦄, d.Reg x → d.Reg y → f (x ⊔ y) = f x ⊔ f y
  rank : ∀ ⦃x⦄, d.Reg x → len (f x) = len x + len (f ⊥)
  deg : ∀ ⦃x⦄, d.Reg x → D.deg (f x) = d.deg x + D.deg (f ⊥)


namespace VarLift

variable {f : L → M} {d : Deg L ℝ} {D : Deg M ℝ} {x y : L} {J : Type*}

lemma mono (h : VarLift f d D) (hx : d.Reg x) (hy : d.Reg y) (hle : x ≤ y) : f x ≤ f y :=
  inf_eq_left.mp ((h.inf hx hy).symm.trans (congrArg f (inf_eq_left.mpr hle)))

lemma pObj [Fintype J] (h : VarLift f d D) {p : Pens J L}
    (hp : ∀ j, d.Reg (p.tgt j)) (hx : d.Reg x) (t) :
    D.pObj (p.map f) t (f x) = d.pObj p t x + (D.deg (f ⊥) + t * len (f ⊥)) := by
  have hl : (p.map f).loss (f x) = p.loss x := by
    unfold Pens.loss
    apply Finset.sum_congr rfl
    intro j _
    change p.w j * (len (f x) - len (f x ⊓ f (p.tgt j))) = _
    rw [← h.inf hx (hp j), h.rank hx, h.rank (h.weak.inf hx (hp j))]
    ring
  rw [Deg.pObj, Deg.pObj, hl, h.deg hx, h.rank hx]
  ring

lemma pressure [Fintype J] (h : VarLift f d D) {p : Pens J L}
    (hn : p.Nonneg) (hp : ∀ j, d.Reg (p.tgt j)) (t) :
    D.P (p.map f) t = d.P p t + (D.deg (f ⊥) + t * len (f ⊥)) := by
  let S := d.pObj p t '' {x | d.Reg x}
  let e := OrderIso.addRight (D.deg (f ⊥) + t * len (f ⊥))
  have he : D.pObj (p.map f) t '' {y | D.Reg y} = e '' S := by
    ext r
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,rfl⟩ := h.surj hy
      exact ⟨_, ⟨x,hx,rfl⟩, (h.pObj hp hx t).symm⟩
    · rintro ⟨_, ⟨x,hx,rfl⟩, rfl⟩
      exact ⟨f x, h.reg hx, h.pObj hp hx t⟩
  have hne : S.Nonempty := ⟨_, ⊥, h.weak.bot, rfl⟩
  have hb : BddAbove S := by
    obtain ⟨C,hC⟩ := h.weak.bdd
    obtain ⟨A,hA⟩ := h.weak.host
    refine ⟨C + max (t * len A) (t * len (⊥ : L)), ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    refine (sub_le_self _ (hn.loss_nonneg _)).trans (add_le_add (hC hx) ?_)
    rcases le_total 0 t with ht|ht
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (len_mono (hA hx)) ht)
    · exact le_max_of_le_right (mul_le_mul_of_nonpos_left (len_mono bot_le) ht)
  rw [Deg.P_eq_sSup, Deg.P_eq_sSup, he]
  change sSup (e '' S) = e (sSup S)
  rw [e.map_csSup hne hb, iSup, Set.image_eq_range]

end VarLift

variable {D : Type} {a : ℝ} {e : QCol D → HMat D → ℝ}
  {v : HMat D → Deg L ℝ} {h : QCol D → Deg L ℝ}
  {V : HMat D → Deg M ℝ} {H : QCol D → Deg M ℝ}
  {bottom top : L}

/-- Transfer the variational inequality along a frame lift. -/
lemma of_lift (f : L → M)
    (hv : ∀ {Y}, 0 ≤ Y → VarLift f (v Y) (V Y))
    (hh : ∀ x, VarLift f (h x) (H x))
    (ha : ∀ {Y}, 0 ≤ Y → ∀ {A}, (v Y).Reg A → ∀ x, (h x).Reg A)
    (hd : DualVar a e V H (f bottom) (f top)) :
    DualVar a e v h bottom top := by
  intro Y hY N I J _ _ _ _ _ _ _ total m B o hm hB ho
  specialize hv hY
  have hb : Label (f ∘ B) (V Y) (f bottom) (f top) := ⟨fun n => hv.reg (hB.reg n),
    fun _ _ h => hv.mono (hB.reg _) (hB.reg _) (hB.mono h),
    congrArg f hB.bot, congrArg f hB.top_eq⟩
  let O (i : I) : Offer D M J := ⟨(o i).rate,(o i).pen.map f,(o i).twist⟩
  have hO (i) : (O i).Ok (V Y) :=
    ⟨(ho i).nonneg, fun j => hv.reg ((ho i).reg j)⟩
  have hdA (i) (A : L) (hA : (v Y).Reg A) (p) :
      deltaAt H (f ∘ B) (m i) (f A) p = deltaAt h B (m i) A p := by
    have hp (S : L) (hS : (v Y).Reg S) :
        (H p.1).P ((m i).pen (f ∘ B) (f S)) p.2 =
        (h p.1).P ((m i).pen B S) p.2 + ((H p.1).deg (f ⊥) + p.2 * len (f ⊥)) := by
      rw [show (m i).pen (f ∘ B) (f S) = ((m i).pen B S).map f from
        (Pens.map_push ⟨(m i).rest,B⟩ (m i).mass S f).symm]
      refine (hh _).pressure ?_ ?_ _
      · rintro (n|_)
        · exact (hm.ok i).nonneg n
        · exact (hm.ok i).pos.le
      · rintro (n|_)
        · exact ha hY (hB.reg n) _
        · exact ha hY hS _
    rw [deltaAt, deltaAt, hp A hA, Function.comp_apply, hp _ (hB.reg _)]
    ring
  have hδ (i) (p) : delta H (f ∘ B) (m i) p = delta h B (m i) p :=
    hdA i _ (hB.reg _) p
  refine (hd hY hm hb hO).congr ?_ ?_
  · intro p _
    simp only [hδ, O]
  · intro p _
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_ ?_)
    · dsimp only [O, cost, Function.comp_apply]
      rw [hv.pressure (ho i).nonneg (ho i).reg, hv.pObj (ho i).reg (hB.reg _)]
      ring
    · dsimp only [O, gain, Pens.map, Move.clamp, Function.comp_apply]
      simp only [hδ]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
      have hs := hv.weak.inf (hB.reg (m i).hi) ((ho i).reg j)
      rw [← hv.inf (hB.reg _) ((ho i).reg j), ← hv.sup (hB.reg _) hs,
        hdA _ _ (hv.weak.sup (hB.reg _) hs)]

end OAI.NumberTheory.BSD.RADCOM.C10.DualVar
