module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Cost

/-!
# Input arithmetic gates

A gate times a sampling template should
* have Laurent height and coefficient field bounded (`Affordable`),
* be GL both ways tame after evaluation (`Works`).

These conditions are ultrafilter eventual: in particular, one can verify
`Works` by exponentially accurate approximation (`Works.of_close`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter
open scoped Classical

namespace BSD.Ad
open H.Row

namespace Sample

abbrev SubNF := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {A B D E : Slot}

def Affordable (p : Place) (K : SubNF) (G : Mat A B Poly) (s : ℝ) : Prop :=
  ∀ᶠ i in p.u, DefinedOver K (G i) ∧ ∃ a, Trim (G i) a ∧ p.lam i * bill a ≤ s

def eval (G : Mat A B Poly) (g : GalAbs ℚ) (z : ℕ → ℂ) : Op A B :=
  fun i => (G i).map (ev g (z i))

def Agrees (p : Place) (G : Mat A B Poly) (g : GalAbs ℚ) (z : ℕ → ℂ)
    (u : BasisChange A B) : Prop :=
  ∀ᶠ i in p.u, u.mat i = eval G g z i

def Works (p : Place) (G : Mat A B Poly) (g : GalAbs ℚ) (z : ℕ → ℂ) (s : ℝ) : Prop :=
  ∃ u : BasisChange A B, Agrees p G g z u ∧ p.Cost u.mat s ∧ p.Cost u.inv s

variable {p : Place} {K : SubNF} {G : Mat A B Poly} {g : GalAbs ℚ} {z : ℕ → ℂ} {s t : ℝ}

section
variable (g z)
open Mat

@[simp] theorem eval_one : eval (1 : Mat A A Poly) g z = 1 :=
  funext fun i => congrFun (Mat.map_one (ev g (z i))) i

@[simp] theorem eval_zero : eval (0 : Mat A B Poly) g z = 0 :=
  funext fun i => congrFun (map_zero (Mat.map (ev g (z i)))) i

variable (G)

@[simp] theorem eval_neg : eval (-G) g z = -eval G g z :=
  funext fun i => congrFun (map_neg (Mat.map (ev g (z i))) G) i

@[simp] theorem eval_add (H : Mat A B Poly) :
    eval (G + H) g z = eval G g z + eval H g z :=
  funext fun i => congrFun (map_add (Mat.map (ev g (z i))) G H) i

@[simp] theorem eval_sub (H : Mat A B Poly) :
    eval (G - H) g z = eval G g z - eval H g z :=
  funext fun i => congrFun (map_sub (Mat.map (ev g (z i))) G H) i

@[simp] theorem eval_mm (H : Mat B D Poly) :
    eval (G ◆ H) g z = eval G g z ◆ eval H g z :=
  funext fun i => congrFun (Mat.map_mm (ev g (z i)) G H) i

@[simp] theorem eval_kron (H : Mat D E Poly) :
    eval (G ⍟ H) g z = eval G g z ⍟ eval H g z :=
  funext fun i => congrFun (Mat.map_kron (ev g (z i)) G H) i

@[simp] theorem eval_bidi (H : Mat D E Poly) :
    eval (G.bidi H) g z = (eval G g z).bidi (eval H g z) :=
  funext fun i => congrFun (Mat.map_bidi (ev g (z i)) G H) i

@[simp] theorem eval_mat (e : Reindex A B) : eval (e.mat Poly) g z = e.mat ℂ :=
  funext fun i => congrFun (Mat.map_mat (ev g (z i)) e) i

@[simp] theorem eval_inl : eval (inl A B Poly) g z = inl A B ℂ :=
  funext fun i => congrFun (Mat.map_inl (ev g (z i))) i

@[simp] theorem eval_inr : eval (inr A B Poly) g z = inr A B ℂ :=
  funext fun i => congrFun (Mat.map_inr (ev g (z i))) i

@[simp] theorem eval_fst : eval (fst A B Poly) g z = fst A B ℂ :=
  funext fun i => congrFun (Mat.map_fst (ev g (z i))) i

@[simp] theorem eval_snd : eval (snd A B Poly) g z = snd A B ℂ :=
  funext fun i => congrFun (Mat.map_snd (ev g (z i))) i

end

namespace Affordable
open Mat

theorem mono (h : Affordable p K G s) (st : s ≤ t) : Affordable p K G t := by
  filter_upwards [h] with i hi
  rcases hi with ⟨d, a, ha, ca⟩
  exact ⟨d, a, ha, ca.trans st⟩

theorem enlarge (h : Affordable p K G s) {L} (hl : K ≤ L) : Affordable p L G s :=
  Eventually.mono h fun _ hi => ⟨hi.1.mono hl, hi.2⟩

theorem nonneg (h : Affordable p K G s) : 0 ≤ s := by
  obtain ⟨i, -, a, ha, ca⟩ := h.exists
  exact le_trans (mul_nonneg (p.pos _).le (bill_nonneg ha.nonneg)) ca

theorem one : Affordable p K (1 : Mat A A Poly) 0 :=
  Eventually.of_forall fun _ => ⟨.one, 0, .one, by simp⟩

theorem zero : Affordable p K (0 : Mat A B Poly) 0 :=
  Eventually.of_forall fun _ => ⟨.zero, 0, .zero, by simp⟩

theorem neg (h : Affordable p K G s) : Affordable p K (-G) s := by
  filter_upwards [h] with i hi
  rcases hi with ⟨d, a, ha, ca⟩
  exact ⟨d.neg, a, ha.neg, ca⟩

theorem add (h : Affordable p K G s) {H : Mat A B Poly}
    (k : Affordable p K H t) : Affordable p K (G + H) (s+t+1) := by
  have he : ∀ᶠ i in p.u, p.lam i * Real.log 2 ≤ 1 :=
    (p.tendsto.mul_const _).eventually (ge_mem_nhds (by simp))
  filter_upwards [h,k,he] with i hi ki ei
  rcases hi with ⟨d, a, ha, ca⟩
  rcases ki with ⟨e, b, hb, cb⟩
  refine ⟨d.add e, _, ha.add hb, ?_⟩
  simpa only [bill_add, bill_extra, mul_add] using add_le_add (add_le_add ca cb) ei

theorem sub (h : Affordable p K G s) {H : Mat A B Poly}
    (k : Affordable p K H t) : Affordable p K (G - H) (s+t+1) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mm (h : Affordable p K G s) {H : Mat B D Poly}
    (k : Affordable p K H t) : Affordable p K (G ◆ H) (s+t) := by
  filter_upwards [h,k] with i hi ki
  rcases hi with ⟨d, a, ha, ca⟩
  rcases ki with ⟨e, b, hb, cb⟩
  refine ⟨d.mul e, _, ha.mul hb, ?_⟩
  simpa only [bill_add, mul_add] using add_le_add ca cb

theorem kron (h : Affordable p K G s) {H : Mat D E Poly}
    (k : Affordable p K H t) : Affordable p K (G ⍟ H) (s+t) := by
  filter_upwards [h,k] with i hi ki
  rcases hi with ⟨d, a, ha, ca⟩
  rcases ki with ⟨e, b, hb, cb⟩
  refine ⟨d.kron e, _, ha.kron hb, ?_⟩
  simpa only [bill_add, mul_add] using add_le_add ca cb

theorem bidi (h : Affordable p K G s) {H : Mat D E Poly}
    (k : Affordable p K H t) : Affordable p K (G.bidi H) (s+t) := by
  filter_upwards [h,k] with i hi ki
  rcases hi with ⟨d, a, ha, ca⟩
  rcases ki with ⟨e, b, hb, cb⟩
  rw [bidi_apply]
  refine ⟨d.bidi e, _, ha.bidi hb, ?_⟩
  simpa only [bill_add, mul_add] using add_le_add ca cb

theorem submatrix (h : Affordable p K G s) {H : Mat D E Poly}
    (f : ∀ i, D i → A i) (g : ∀ i, E i → B i)
    (hf : ∀ i, Function.Injective (f i)) (hg : ∀ i, Function.Injective (g i))
    (eqn : ∀ i, H i = (G i).submatrix (f i) (g i)) :
    Affordable p K H s := by
  filter_upwards [h] with i hi
  rcases hi with ⟨d, a, ha, ca⟩
  rw [eqn]
  exact ⟨d.submatrix _ _, a, ha.submatrix (hf _) (hg _), ca⟩

theorem graph {f : ∀ i, B i → A i} (hf : ∀ i, Function.Injective (f i)) :
    Affordable p K (graph Poly f) 0 := by
  refine one.submatrix (fun _ a => a) f (fun _ => Function.injective_id) hf ?_
  intro i
  refine Matrix.ext fun a b => ?_
  by_cases h : a = f i b
  · simp [Mat.graph, h]
  · simp [Mat.graph, h, Ne.symm h]

theorem tr_graph {f : ∀ i, B i → A i} (hf : ∀ i, Function.Injective (f i)) :
    Affordable p K (Mat.graph Poly f).tr 0 := by
  refine one.submatrix f (fun _ a => a) hf (fun _ => Function.injective_id) ?_
  intro; ext; simp [Mat.graph, Matrix.one_apply]

theorem perm (e : Reindex A B) : Affordable p K (e.mat Poly) 0 :=
  graph fun i => (e i).injective

theorem inl : Affordable p K (inl A B Poly) 0 := graph fun _ => Sum.inl_injective
theorem inr : Affordable p K (inr A B Poly) 0 := graph fun _ => Sum.inr_injective
theorem fst : Affordable p K (fst A B Poly) 0 := tr_graph fun _ => Sum.inl_injective
theorem snd : Affordable p K (snd A B Poly) 0 := tr_graph fun _ => Sum.inr_injective

end Affordable
end Sample

/-! ## Perturbation -/

namespace Place

open Mat

variable {A B : Slot} {p : Place} {f f' : Op A B} {s t : ℝ}

theorem Cost.congr_eval (h : p.Cost f s) (e : ∀ᶠ i in p.u, f i = f' i) :
    p.Cost f' s :=
  Pays.smaller h (e.mono fun _ hi => le_of_eq (congrArg _ hi.symm))

open scoped Matrix.Norms.L2Operator

theorem Cost.one_sub_unit {x : Op A A} (h : p.Cost x t) (ht : t < 0) :
    ∃ v : BasisChange A A,
      (∀ᶠ i in p.u, v.mat i = 1 - x i) ∧ p.Cost v.mat 0 ∧ p.Cost v.inv 0 := by
  have he : ∀ᶠ i in p.u, (x i).opNorm ≤ 1/2 := by
    obtain ⟨s,ts,hs⟩ := exists_between ht
    filter_upwards [h s ts, (p.budget_tendsto (neg_pos.mpr hs)).eventually (eventually_ge_atTop 2)]
      with i hi lo
    refine hi.trans ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_)
    simpa [← budget_add] using mul_le_mul_of_nonneg_left lo (p.budget_pos s i).le
  let v (i : ℕ) : (Matrix (A i) (A i) ℂ)ˣ :=
    if hn : ‖x i‖ < 1 then Units.oneSub _ hn else 1
  have hv : ∀ᶠ i in p.u, (v i).val = 1 - x i := by
    filter_upwards [he] with i hi
    have h' : ‖x i‖ < 1 := by
      rw [← Matrix.opNorm_eq_norm]; exact lt_of_le_of_lt hi (by norm_num)
    simp [v, h']
  refine ⟨⟨fun i => (v i).val, fun i => (v i).inv, funext fun i => (v i).val_inv,
    funext fun i => (v i).inv_val⟩, hv, ?_, ?_⟩
  · refine (Cost.one.add ((h.mono ht.le).neg)).congr_eval ?_
    exact hv.mono fun i hi => (by simpa [sub_eq_add_neg] using hi.symm)
  · refine (Pays.const 2).smaller ?_
    filter_upwards [he, hv] with i hi hj
    let z := (v i).inv
    change z.opNorm ≤ 2
    have a : (v i).val * z = 1 := (v i).val_inv
    rw [hj, sub_mul, one_mul] at a
    have : z.opNorm ≤ 1 + 1/2 * z.opNorm :=
      calc
        z.opNorm = (1 + x i * z).opNorm := congrArg _ (sub_eq_iff_eq_add.mp a)
        _ ≤ _ := (Matrix.opNorm_add_le ..).trans <| add_le_add Matrix.opNorm_one_le <|
          (Matrix.opNorm_mul_le ..).trans (mul_le_mul_of_nonneg_right hi z.opNorm_nonneg)
    linarith only [this]

theorem Cost.perturb {u : BasisChange A B} {r : ℝ}
    (h : p.Cost u.mat s) (hi : p.Cost u.inv r)
    (hc : p.Cost (u.mat - f) t) (hr : t+r < 0) :
    ∃ v : BasisChange A B,
      (∀ᶠ i in p.u, v.mat i = f i) ∧ p.Cost v.mat s ∧ p.Cost v.inv r := by
  obtain ⟨v,hv,hk,hl⟩ := (hc.mm hi).one_sub_unit hr
  refine ⟨v.mul u, ?_, ?_, ?_⟩
  · filter_upwards [hv] with i hh
    change v.mat i * u.mat i = f i
    have eu : u.inv i * u.mat i = 1 := congrFun u.im i
    rw [hh, Matrix.sub_mul, mm_apply, Matrix.mul_assoc, eu]
    simp
  · simpa using hk.mm h
  · simpa using hi.mm hl

end Place

namespace Sample

variable {p : Place} {A B : Slot} {G : Mat A B Poly}
  {g : GalAbs ℚ} {z : ℕ → ℂ} {s t : ℝ} {u v : BasisChange A B}

theorem Agrees.eventually (h : Agrees p G g z u) (k : Agrees p G g z v) :
    ∀ᶠ i in p.u, u.mat i = v.mat i ∧ u.inv i = v.inv i := by
  filter_upwards [h,k] with i hi ki
  have e := hi.trans ki.symm
  have left : u.inv i * u.mat i = 1 := congrFun u.im i
  have right : v.mat i * v.inv i = 1 := congrFun v.mi i
  refine ⟨e, ?_⟩
  calc
    _ = u.inv i * (v.mat i * v.inv i) := by rw [right, Matrix.mul_one]
    _ = _ := by rw [← e, ← Matrix.mul_assoc, left, Matrix.one_mul]

theorem Agrees.cost (h : Agrees p G g z u) (w : Works p G g z s) :
    p.Cost u.mat s ∧ p.Cost u.inv s := by
  obtain ⟨_,k,h1,h2⟩ := w
  exact ⟨h1.congr_eval ((k.eventually h).mono fun _ => And.left),
    h2.congr_eval ((k.eventually h).mono fun _ => And.right)⟩

theorem Works.mono (h : Works p G g z s) (st : s ≤ t) : Works p G g z t := by
  obtain ⟨_,k,h1,h2⟩ := h
  exact ⟨_, k, h1.mono st, h2.mono st⟩

theorem Works.of_close (h : p.Cost u.mat s) (i : p.Cost u.inv s)
    (c : p.Cost (u.mat - eval G g z) t) (ts : t+s < 0) :
    Works p G g z s :=
  h.perturb i c ts

theorem Agrees.one : Agrees p (1 : Mat A A Poly) g z (.refl _) :=
  Eventually.of_forall fun _ => by simp

theorem Works.one : Works p (1 : Mat A A Poly) g z 0 :=
  ⟨_, .one, Place.Cost.one, Place.Cost.one⟩

end Sample
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
