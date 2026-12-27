module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.AdapterDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Climate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

/-! Algebraic adapter. -/

namespace Adapter

open Flat
open scoped Classical

attribute [local simp ←] WithBot.coe_mul WithBot.coe_add
variable {P Q d I J : Type}

theorem exp_scale {u : ℝ} (hu : 0 < u) (x) :
    (wbExp (wbScale u x) : ℝ) = (wbExp x : ℝ) ^ u := by
  induction x with
  | bot => simp [Real.zero_rpow hu.ne']
  | coe x => simp [← Real.exp_mul, mul_comm]

theorem exp_lse [Fintype J] [Nonempty J] (u : ℝ) (f : J → WithBot ℝ) :
    (wbExp (lse u f) : ℝ) = combine u (fun j => wbExp (f j)) := by
  unfold combine
  split
  next hu =>
    rw [lse, _root_.ite_eq_left hu, exp_scale hu, OrderIso.apply_symm_apply]
    simp [finsum_eq_sum_of_fintype, exp_scale (inv_pos.mpr hu)]
  next hu =>
    obtain ⟨i,hi⟩ := exists_lse_nonpos (not_lt.mp hu) f
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ =>
      wbExp.monotone (le_lse u f j))
    rw [hi]; exact Finset.le_sup' (fun j => (wbExp (f j) : ℝ)) (Finset.mem_univ i)

theorem sep_iff [Nonempty P] (F : Format P I) (v : I → ℚ) :
    F.Sep v ↔ F.asH.Sep v := by
  constructor
  · intro h
    induction h with
    | one => exact .const 1
    | mono h => exact H.Format.Local.sep @h
    | mul _ _ h g => exact h.mul g
  intro h
  by_cases hz : v = 0
  · subst v; exact .const 0
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz
  let s := F.finite_support.toFinset
  rw [funext (fun i => h.factor b hb s i (fun p hp =>
    Format.off (F := F) (mt F.finite_support.mem_toFinset.mpr hp) i b))]
  apply Format.Sep.mul (.const _)
  apply Format.Sep.finset_prod
  intro p _
  apply Format.Sep.mono (x := p)
  intro i j he
  have : F.asH.mix {p} i b = F.asH.mix {p} j b :=
    F.asH.eq_mix (fun q hq => F.asH.trans (F.asH.mix_in hq)
      (by rw [Set.mem_singleton_iff.mp hq]; exact he))
      (fun _ hq => F.asH.mix_out hq)
  dsimp only; rw [this]

section
variable (p : TF (Point d) ℚ)

/-- Multiplicative viewpoint of TF -/
def val : SVal d :=
  fun _ F a =>
    have := F.finite
    wbExp (p.on F.asH a)

theorem val_eq [Finite I] (F : Format (Point d) I) (a : I → ℚ) :
    val p F a = wbExp (p.on F.asH a) := rfl

theorem val_zero (F : Format (Point d) I) : val p F 0 = 0 := by
  have := F.finite
  simp [val_eq,TF.on,Ten.of]

theorem scalar (ht : p.Triv) (he : p.dist e 0 = 1) :
    Scalar (val p) where
  zero := val_zero p
  one_le F a h := by
    have := F.finite
    rw [val_eq]
    change (1 : NNReal) ≤ _
    rw [← wbExp_zero,wbExp.le_iff_le]
    exact ht.nonneg h
  mul F G a b := by
    have := F.finite
    have := G.finite
    rw [val_eq,val_eq,val_eq]
    change (wbExp (p (Ten.of F.asH a * Ten.of G.asH b)) : ℝ) = _
    rw [p.mul, wbExp_add]; rfl
  restrict {I J} _ F G a K h := by
    have := G.finite
    rw [val_eq, val_eq]
    apply wbExp.monotone
    let k : Ker (Box.of F.asH) (Box.of G.asH) ℚ :=
      ⟨fun i j => K (j,i), ((sep_iff _ _).mp h).comp Prod.swap (fun _ _ _ e => ⟨e.2,e.1⟩)⟩
    have e : k.act a = fun j => ∑ i, K (j,i) * a i := by
      funext j; rw [Ker.act_apply]
      change (∑ᶠ i : I, a i * K (j,i)) = _
      simp [finsum_eq_sum_of_fintype,mul_comm]
    rw [← e]
    refine p.act_le k ?_ a
    intros; rw [ht]; simp only [LogVal.trivial]; split <;> simp
  diag n _ _ := by
    cases isEmpty_or_nonempty n
    · rw [show (fun i : n × n => _) = (0 : n × n → ℚ) from Subsingleton.elim ..,val_zero]
      simp
    erw [val_eq, ← funext (Ten.wire_val (K := ℚ) e (0 : Point d) n)]
    change (wbExp (p (Ten.wire _ e 0 n)) : ℝ) = _
    rw [p.wire,he,one_mul,Nat.card_eq_fintype_card,wbExp_log (show (0:ℝ) < Fintype.card n from Nat.cast_pos.mpr Fintype.card_pos)]

/-- Ordinary sum -/
theorem val_add [Fintype d] (s : Finset (Point d))
    (hw : p.width s ≤ max 1 (∑ x ∈ s, pointNorm x))
    (F : Format (Point d) I) (h : F.On s) (u v : I → ℚ) :
    val p F (u+v) ≤ tagCost s * max (val p F u) (val p F v) := by
  have := F.finite
  rw [val_eq, val_eq, val_eq]
  have := wbExp.monotone (p.add_le (b := Box.of F.asH) (F.asH_on.mpr h) u v)
  rw [wbExp_add, wbExp.monotone.map_max] at this
  refine (NNReal.coe_le_coe.mpr this).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_max, wbExp_coe,mul_comm]
  gcongr
  rwa [tagCost,Real.rpow_def_of_pos (by norm_num),mul_comm (p.width _),
    Real.exp_le_exp,mul_le_mul_iff_right₀ (Real.log_pos (by norm_num))]

end

section
variable [Fintype d] {p : SVal d} (h : Climate p)

def cost (a : Ten (Point d) ℚ) : WithBot ℝ :=
  wbExp.symm ⟨p (Format.ofH a.fmt) a.val, h.nonneg _ _⟩

theorem cost_eq (a) :
    (wbExp (cost h a) : ℝ) = p (Format.ofH a.fmt) a.val := by
  rw [cost, OrderIso.apply_symm_apply]; rfl

/-- TF under the hood of P2's geometric functional. -/
def ofVal : TF (Point d) ℚ where
  toFun := cost h
  logVal := LogVal.trivial ℚ
  ne_bot_iff a := by
    rw [Ne, ← wbExp_eq_zero, ← NNReal.coe_eq_zero, cost_eq,Ten.NZ]
    exact ⟨fun g e => g (by rw [e,h.zero]), fun g => (h.pos _ g).ne'⟩
  scalar x := by
    apply wbExp.injective
    apply NNReal.eq; rw [cost_eq]
    by_cases hz : x = 0
    · subst x; simp; exact h.zero _
    rw [LogVal.trivial_of_ne hz,wbExp_zero]
    exact h.sep_eq (.const x) fun e => hz (congrFun e ())
  mul a b := by
    apply wbExp.injective
    apply NNReal.eq; rw [wbExp_add, NNReal.coe_mul, cost_eq,cost_eq,cost_eq]
    exact h.mul (Format.ofH a.fmt) (Format.ofH b.fmt) a.val b.val
  act_le {b c} k _ u := by
    let := Fintype.ofFinite b.I
    rw [← wbExp.le_iff_le, ← NNReal.coe_le_coe, cost_eq, cost_eq]
    rw [show k.act u = fun j => ∑ i, k.val i j * u i from funext fun j => by
      simp [Ker.act_apply,finsum_eq_sum_of_fintype, mul_comm]]
    exact h.restrict (Format.ofH b.fmt) (Format.ofH c.fmt) u (fun z => k.val z.2 z.1)
      ((sep_iff _ _).mpr <| k.sep.comp Prod.swap (fun _ _ _ e => ⟨e.2,e.1⟩))
  add_bound s := by
    obtain ⟨k,pos,m⟩ := h.add s
    refine ⟨Real.log k, fun b hb u v => ?_⟩
    rw [← wbExp.le_iff_le, wbExp_add, wbExp.monotone.map_max, ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_max,cost_eq,cost_eq,cost_eq, wbExp_log pos,mul_comm]
    exact m (Format.ofH b.fmt) (b.fmt.on_iff.mp hb) u v

@[simp] theorem val_ofVal : @val d (ofVal h) = p := by
  funext I F a
  have := F.finite
  exact cost_eq h (Ten.of F.asH a)

end

section
variable (s : Finset P) (hs : s.Nonempty)
    [Fintype J] {ι : J → s → Type} [∀ j x, Finite (ι j x)]
    (A : (j : J) → (∀ x, ι j x) → ℚ)

include hs in
theorem stack :
    Ten.IsStack s (fun j => Ten.of (H.Format.legs (↑)) (A j))
      (Ten.of (H.Format.legs (↑)) (blockSum A)) := by
  let B : Box.Blocks s (fun j => Box.legs (↑) (ι j)) (Box.legs (↑) (fun x => Σ j, ι j x)) :=
    { ne := hs
      on := H.Format.legs_on (fun p => p.property)
      emb := fun j =>
        { toFun := fun i x => ⟨j,i x⟩
          agrees_iff := by
            intro p i k
            constructor
            · intro h x e
              have := sigma_mk_injective (h x e)
              exact this
            · intro h x e
              exact congrArg (Sigma.mk j) (h x e) }
      disjoint := by
        intro i j u v x hx e
        exact congrArg Sigma.fst (e ⟨x,hx⟩ rfl) }
  refine ⟨B,B.eq_stack (v := blockSum A) (u := A) ?_ ?_⟩
  · intro j i
    change blockSum A (fun x => ⟨j,i x⟩) = _
    unfold blockSum
    rw [Finset.sum_eq_single j]
    · rw [_root_.dite_eq_left (fun _ => rfl)]
    · intro k _ hk
      exact _root_.dite_eq_right (fun h => hk (h ⟨_,hs.choose_spec⟩).symm)
    · simp
  · intro i hi
    unfold blockSum; apply Finset.sum_eq_zero
    intro j _
    apply _root_.dite_eq_right
    intro e
    refine hi ⟨⟨j,fun x => e x ▸ (i x).2⟩, ?_⟩
    change (fun x => (⟨j,e x ▸ (i x).2⟩ : Σ j, ι j x)) = _
    funext x
    clear hi
    cases (e x)
    rfl

end

theorem val_legs (p : TF (Point d) ℚ) (f : P → Point d)
    [Finite J] (x : J → P) {ι : J → Type} [∀ j, Finite (ι j)]
    (a : (∀ j, ι j) → ℚ) :
    val p (Format.pi (fun j => f (x j))) a =
      wbExp ((p.pull f).on (H.Format.legs x) a) := by
  rw [val_eq, Format.asH_pi, ← H.Format.map_legs]; rfl

/-- Direct sum rule on page. -/
theorem val_page (p : TF (Point d) ℚ) (P : Page d) (s : Finset (Plane d)) (hs : s.Nonempty)
    [Fintype J] [Nonempty J] {ι : J → s → Type} [∀ j x, Finite (ι j x)]
    (A : (j : J) → (∀ x, ι j x) → ℚ) :
    val p (Format.pi (fun x : s => P.place x)) (blockSum A) =
      combine ((p.pull P.place).width s)
        (fun j => val p (Format.pi (fun x : s => P.place x)) (A j)) := by
  simp only [val_legs p P.place ((↑) : s → _),TF.on]
  rw [TF.stack _ (stack s hs A),exp_lse]

theorem ofVal_width [Fintype d] {p : SVal d} (h : Climate p)
    (P : Page d) (x y : Plane d) :
    ((ofVal h).pull P.place).width {x,y} = planeDist x y := by
  have e := val_page (ofVal h) P {x,y} (by simp) (ι := fun _ _ => Unit) (fun _ : Bool => fun _ => 1)
  rw [val_ofVal,h.bit,h.toScalar.one,combine_bool (TF.width_nonneg _ _),
      Real.rpow_right_inj (by norm_num) (by norm_num)] at e
  exact e.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Adapter
