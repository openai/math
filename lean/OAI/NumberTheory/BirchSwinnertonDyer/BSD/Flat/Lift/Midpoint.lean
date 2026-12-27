module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Modular

/-!
# Midpoint insertion

We compare against a menu of two alternative half wires,
instead of a stack as in H. This simplifies the midpoint
contraction: in different terms of the modular comparison we may
**push** the midpoint onto different endpoints. For each word
in the menu choose the majority endpoint. The word is then
covered by a whole-interval wire of half the rate (plus loops at
the endpoints which have price zero).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter

open Set Topology

variable {P Q K : Type} [Field K] {x y z t : Ten P K} {n m : ℕ}

/-! ### Factors -/

def Piece (x y : Ten P K) : Prop :=
  ∃ (e : Box.Emb x.toBox y.toBox) (s : K), x.val = s • (y.val ∘ e)

namespace Piece

lemma term (h : Piece x y) {B : Box P} {v : B.I → K}
    (g : Term x B v) : Term y B v := by
  obtain ⟨e,s,f⟩ := h
  obtain ⟨k,r,hk,rfl⟩ := g
  refine ⟨(e.ker K).transpose.trans k, r*s, ?_, ?_⟩
  · convert (hk.transpose.trans_emb e).transpose using 2
    ext
    exact finsum_congr (fun _ ↦ mul_comm ..)
  · rw [Ker.act_trans, f, Ker.act_smul, smul_smul]
    rw [show (e.ker K).transpose.act y.val = _ from funext (e.transpose_ker_act _)]
    rfl

lemma iso (e : x.Iso y) : Piece x y :=
  ⟨e.toEmb,1,by rw [one_smul]; exact (funext e.val_eq).symm⟩

lemma refl (x : Ten P K) : Piece x x := iso (.refl x)

lemma trans (h : Piece x y) (g : Piece y z) : Piece x z := by
  obtain ⟨e,a,f⟩ := h
  obtain ⟨j,b,k⟩ := g
  refine ⟨e.trans j, a*b, ?_⟩
  rw [f,k, ← smul_smul]
  rfl

lemma mul (h : Piece x y) (g : Piece z t) : Piece (x*z) (y*t) := by
  obtain ⟨e,a,f⟩ := h
  obtain ⟨j,b,k⟩ := g
  refine ⟨e.prod j, a*b, funext fun i ↦ ?_⟩
  rw [Ten.mul_val, f, k]
  exact mul_mul_mul_comm ..

lemma one (hx : x.NZ) : Piece 1 x :=
  let ⟨i,h⟩ := x.nz_iff.mp hx
  ⟨.point i,_,funext fun _ ↦ (inv_mul_cancel₀ h).symm⟩

lemma left (h : Piece x y) (nz : z.NZ) : Piece x (y*z) :=
  (iso (Ten.Iso.mulOne x).symm).trans (h.mul (one nz))

lemma right (h : Piece x z) (nz : y.NZ) : Piece x (y*z) :=
  (iso (Ten.Iso.oneMul x).symm).trans ((one nz).mul h)

lemma exponent (hx : x.NZ) (hm : m ≤ n) : Piece (x^m) (x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ((refl _).left (hx.pow k)).trans (iso (Ten.Iso.powAdd ..).symm)

lemma bundle (hx : x.NZ) {a b} (hm : a*m ≤ b*n) : Piece ((x^a)^m) ((x^b)^n) :=
  (iso (Ten.Iso.powMul ..).symm).trans ((exponent hx hm).trans (iso (Ten.Iso.powMul ..)))

end Piece

lemma term_return {u : Ten Q K} {B : Box P} {i : P → Q} {v : B.I → K}
    (h : Term u (B.push i) v) (f : Q → P) (hf : Function.LeftInverse f i) :
    Term (u.push f) B v := by
  obtain ⟨k,r,hk,rfl⟩ := h
  refine ⟨⟨k.val, ?_⟩,r,hk,rfl⟩
  have e : B.fmt = (B.fmt.map i).map f := by
    rw [H.Format.map_map, show (fun p ↦ f (i p)) = id from funext hf, H.Format.map_id]
  rw [e]
  exact (k.push f).sep

lemma menu_return {J : Type} {i : P → Q} {u : J → Ten Q K}
    (h : MenuSupply u (t.push i)) (nz : x.NZ)
    (g : ∀ {n} (w : Fin n → J), ∃ f : Q → P, Function.LeftInverse f i ∧
      Piece ((wordProduct u w).push f) (x^n)) :
    x.Supplies t := by
  refine ⟨fun _ ↦ nz, fun c hc e he ↦ ?_⟩
  filter_upwards [h c hc e he] with N hN n hn s
  specialize hN n hn
  rw [← Ten.push_pow] at hN
  refine (hN s).mp ?_
  rintro _ ⟨w,h⟩
  obtain ⟨f,hf,hg⟩ := g w
  exact hg.term (term_return h f hf)

/-! ### Half-wire gadget -/

def half (K : Type) [Field K] (a b : P) : Bool → Ten (Option P) K
  | true => Ten.wire K (some a) none Bool
  | false => Ten.wire K none (some b) Bool

def wholeWire (K : Type) [Field K] (a b : P) (k : ℕ) : Ten P K :=
  (Ten.wire K a a Bool ^ (2*k) * Ten.wire K b b Bool ^ (2*k)) *
    Ten.wire K a b Bool ^ k

lemma wholeWire_nz (a b : P) (k : ℕ) : (wholeWire K a b k).NZ := by
  simp [wholeWire, Ten.wire_nz]

lemma half_nz (a b : P) (i) : (half K a b i).NZ := by
  cases i <;> exact Ten.wire_nz _ _ _

lemma half_return (a b : P) (k : ℕ) (w : Fin n → Bool) :
    ∃ z : P, Piece
      ((wordProduct (fun i ↦ half K a b i ^ (2*k)) w).push (·.getD z))
      (wholeWire K a b k ^ n) := by
  set j := hist w true
  have hj : j.val ≤ n := by omega
  unfold wholeWire
  let e := Ten.Iso.histBin (fun i ↦ half K a b i ^ (2*k)) w j rfl
  have e' := (Ten.Iso.mulPow (Ten.wire K a a Bool ^ (2*k))
    (Ten.wire K b b Bool ^ (2*k)) n)
  rcases le_total (n-j.val) j.val with h|h
  · refine ⟨a, (Piece.iso (e.push _)).trans
      (Piece.trans ?_ (Piece.iso (Ten.Iso.mulPow ..).symm))⟩
    simp only [half, Ten.push_mul, Ten.push_pow, Ten.push_wire, Option.getD_some, Option.getD_none]
    refine Piece.mul (Piece.trans (Piece.left ?_ ?_) (Piece.iso e'.symm))
      (Piece.bundle (Ten.wire_nz _ _ _) ?_)
    · exact Piece.exponent ((Ten.wire_nz _ _ _).pow _) hj
    · simp [Ten.wire_nz]
    · rw [mul_comm 2, mul_assoc]
      gcongr; omega
  · refine ⟨b, (Piece.iso (e.push _)).trans
      (Piece.trans ?_ (Piece.iso (Ten.Iso.mulPow ..).symm))⟩
    simp only [half, Ten.push_mul, Ten.push_pow, Ten.push_wire, Option.getD_some, Option.getD_none]
    refine (Piece.iso (Ten.Iso.mulComm ..)).trans (Piece.mul
      (Piece.trans (Piece.right (Piece.exponent ?_ (by omega)) ?_) (Piece.iso e'.symm))
      (Piece.bundle ?_ ?_))
    · simp [Ten.wire_nz]
    · simp [Ten.wire_nz]
    · exact Ten.wire_nz _ _ _
    · rw [mul_comm 2, mul_assoc]
      gcongr; omega

lemma wholeWire_real (F : TF P K) (a b : P) (k : ℕ) :
    F.real (wholeWire K a b k) = k * (F.dist a b * Real.log 2) := by
  unfold wholeWire
  rw [F.real_mul, F.real_mul]
  · simp [TF.real_pow, TF.real_wire, Nat.card_eq_fintype_card]
  all_goals simp [Ten.wire_nz]

variable [NumberField K] [Finite P]

lemma rel_menu {J : Type} [Finite J] [Nonempty J] [Finite Q] [Nonempty Q] {i : P → Q}
    {u : J → Ten Q K} (nz : ∀ j, (u j).NZ) (ht : t.NZ) {w} (hw : 0 < w)
    (h : ∀ F : TF Q K, F.Modular → (F.pull i).width (full P) = w →
      ∃ j, (F.pull i).real t ≤ F.real (u j)) :
    MenuSupply u (t.push i) := by
  refine menu_complete (nz Classical.ofNonempty) fun F hm _ ↦ ?_
  suffices ∃ j, (F.pull i).real t ≤ F.real (u j) by
    obtain ⟨j,hj⟩ := this
    refine ⟨j, ?_⟩
    rw [← F.coe_real (t := t.push i) ht, ← F.coe_real (nz _), WithBot.coe_le_coe]
    exact hj
  rcases ((F.pull i).width_nonneg (full P)).eq_or_lt with hz|hz
  · have := (hm.pull i).triv.real_bound t (Box.on_full _)
    rw [← hz, zero_mul] at this
    exact ⟨Classical.ofNonempty,this.trans (hm.triv.real_nonneg _)⟩
  simpa [F.pull_scale, hw, hz] using h _ (hm.scale _ (div_pos hw hz))
    (by simp [F.pull_scale, hz.ne'])

lemma failure_extension {F : TF P K} (hm : F.Modular) {a b : P} {k : ℕ}
    (hx : x.NZ) (ht : t.NZ)
    (h : k * (F.dist a b * Real.log 2) < F.real t - F.real x) :
    ∃ G : TF (Option P) K, G.Modular ∧ (G.pull some).Normalized ∧
      ∀ i, ↑(2*k) * G.real (half K a b i) <
        (G.pull some).real t - (G.pull some).real x := by
  by_contra! hf
  let u i := half K a b i ^ (2*k)
  have nz i := (half_nz (K := K) a b i).pow (2*k)
  have xn : (x.push some).NZ := hx
  have ms : MenuSupply (fun i ↦ x.push some * u i) (t.push some) := by
    refine rel_menu (fun i ↦ xn.mul (nz i)) ht zero_lt_one fun G hg w ↦ ?_
    obtain ⟨i,e⟩ := hf G hg ⟨(hg.pull some).triv,w⟩
    refine ⟨i,?_⟩
    rw [G.real_mul xn (nz i), G.real_pow, ← G.pull_real, ← sub_le_iff_le_add']
    exact e
  apply h.not_ge
  rw [← wholeWire_real, sub_le_iff_le_add', ← F.real_mul hx (wholeWire_nz _ _ _)]
  refine F.real_le ht (hm.mono (menu_return ms (hx.mul (wholeWire_nz _ _ _)) ?_))
  intro n w
  obtain ⟨z,hz⟩ := half_return (K := K) a b k w
  let e : (wordProduct (fun i ↦ x.push some * u i) w).Iso (x.push some ^ n * wordProduct u w) :=
    Ten.Iso.piMul (fun _ ↦ x.push some) (fun i ↦ u (w i))
  refine ⟨(·.getD z), fun _ ↦ rfl, (Piece.iso (e.push _)).trans
    (Piece.trans ?_ (Piece.iso (Ten.Iso.mulPow ..).symm))⟩
  rw [Ten.push_mul, Ten.push_pow, Ten.push_push, show (fun p ↦ (some p).getD z) = id from rfl, Ten.push_id]
  exact (Piece.refl _).mul hz

def radius (a b : P) (G : TF (Option P) K) :=
  max (G.dist (some a) none) (G.dist none (some b))

lemma approx_mid {F : TF P K} (hm : F.Modular) (hn : F.Normalized) {a b : P}
    {U} (hU : U ∈ 𝓝 F) {r} (hr : F.dist a b / 2 < r) :
    ∃ G : TF (Option P) K, G.Modular ∧ (G.pull some).Normalized ∧
      (G.pull some) ∈ U ∧ radius a b G ≤ r := by
  let : Nonempty P := ⟨a⟩
  have h := (mul_lt_mul_iff_left₀ log_two_pos).mpr
    (show F.dist a b < 2*r by linarith)
  obtain ⟨k,hk,c,d,hc,hd,hf,sw⟩ := F.switch hn U hU (2*r * Real.log 2) 0 _ (sub_pos.mpr h)
  rw [sub_sub_cancel] at hf
  obtain ⟨G,hg,n,g⟩ := failure_extension hm hc hd hf
  obtain ⟨h₁,h₂⟩ := sw _ n
  have k0 : (0:ℝ) < k := by positivity
  have g' i : G.real (half K a b i) ≤ r * Real.log 2 := by
    have := (g i).le.trans h₁
    push_cast at this
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*k by positivity)
    linarith only [this]
  refine ⟨G,hg,n,?_,?_⟩
  · by_contra hout
    specialize h₂ hout
    rw [mul_zero] at h₂
    exact (g true).not_ge (h₂.trans (mul_nonneg (by positivity) (hg.triv.real_nonneg _)))
  · exact max_le ((div_le_iff₀ log_two_pos).mpr (g' true))
      ((div_le_iff₀ log_two_pos).mpr (g' false))

theorem modular_midpoint (K : Type) [Field K] [NumberField K] :
    (ClassTF.modular K).Midpoint := by
  refine (ClassTF.modular K).midpoint_of_normalized
    (fun h ↦ TF.Modular.triv h) (fun h ↦ TF.Modular.scale h) ?_
  intro P _ F hm hn a b
  have hc : Continuous (radius (K := K) a b) := (TF.continuous_dist ..).max (TF.continuous_dist ..)
  let S r := {G : TF (Option P) K |
    G.Modular ∧ (G.pull some).Normalized ∧ radius a b G ≤ r}
  have cp r : IsCompact (S r) := by
    refine TF.isCompact_of_bdd (TF.isClosed_setOf_modular.inter
      ((TF.isCompact_normalized.isClosed.preimage (TF.continuous_pull some)).inter
        (isClosed_le hc continuous_const))) (fun x ↦ ⟨LogVal.trivial K x,
          fun G h ↦ by rw [h.1.triv]⟩) (fun p q ↦ ⟨max 1 r + max 1 r, fun G h ↦ ?_⟩)
    have bd (p) : G.dist (some a) p ≤ max 1 r := by
      cases p with
      | none => exact le_max_of_le_right (le_trans (le_max_left ..) h.2.2)
      | some x =>
        rw [← G.pull_dist]
        exact le_max_of_le_left (((G.pull some).dist_le_full ..).trans_eq h.2.1.2)
    exact (G.dist_triangle p (some a) q).trans
      (add_le_add (by rw [G.dist_comm]; exact bd p) (bd q))
  let f (G : TF (Option P) K) := G.pull some
  have cf : Continuous f := TF.continuous_pull some
  have hit {r} (hr : F.dist a b / 2 < r) : F ∈ f '' S r := by
    rw [← ((cp r).image cf).isClosed.closure_eq]
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨G,hg,n,g,e⟩ := approx_mid hm hn hU hr
    exact ⟨_,g,G,⟨hg,n,e⟩,rfl⟩
  obtain ⟨R,hR⟩ := exists_gt (F.dist a b / 2)
  obtain ⟨G,hG,eG⟩ := hit hR
  obtain ⟨M,hM,min⟩ := ((cp R).inter_right
    (isClosed_eq cf (continuous_const (y := F)))).exists_isMinOn ⟨G,hG,eG⟩ hc.continuousOn
  refine ⟨M,hM.1.1,hM.2,max_le_iff.mp (show radius a b M ≤ _ from ?_)⟩
  by_contra! h
  obtain ⟨r,hr,e⟩ := exists_between h
  obtain ⟨G,hG,eG⟩ := hit hr
  exact e.not_ge ((min (a := G)
    ⟨⟨hG.1,hG.2.1,hG.2.2.trans (e.le.trans hM.1.2.2)⟩,eG⟩).trans hG.2.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
