module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Anneal
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Candidate
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Rear
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Invariants for the annealing update

A violation of stability will trigger an anneal. The update
* preserves the glow bounds since it contracts calls, even after fresh
  shifts;
* preserves the guard up to a rounding error, since testing the guard
  after update reduces to tests before update on the *joint* reading.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Pad
open Sheet NFlag Beacon OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information

variable {W : Coh} [W.Metric] {G σ : Type} [AddCommGroup G]
  {α γ β κ : Type} {D : ℕ}
  {q : Param} {P : Polar W G D σ} {S : Pad W G}
  {x z : σ → Fl W} {δ : ℝ}
  {s : α → γ} {r : β → κ}
  [AddCommGroup γ] [AddCommGroup κ]
  {Q p : Fl W} (a : S.book.Enc α) (b : S.book.Enc β)

def update (S : Pad W G) (b : S.book.Enc β)
    (g : β → G) (Q p : Fl W) (z : σ → Fl W) (v : σ) : Fl W :=
  anneal (S.rear b g) Q p (z v)

variable [BackAPI] [W.Strict] [W.TensorCompat] [Coh.Book.EncAPI]

/-! ### The guard -/

theorem Guard.both (h : S.Guard q x z δ)
    (v : σ) (hx : (x v).host = W.H S.sep) (hz : (z v).host = W.H S.sep)
    (hs : Uniform s) (g f : γ → G) :
    ((S.shift a (g ∘ s)).act (a.scaled q s * z v)).d₂
      ((S.shift a (f ∘ s)).act (a.scaled q s * x v)) ≤ δ := by
  have e : f ∘ s = fun u => (g ∘ s) u + ((fun w => -g w + f w) ∘ s) u := by
    funext; simp
  rwₒ [e, shift_add, Arr.act_comp, (S.iso_shift ..).push.d₂]
  exact h a hs _ _

theorem Guard.joint (h : S.Guard q x z δ)
    (v : σ) (hx : (x v).host = W.H S.sep) (hz : (z v).host = W.H S.sep)
    (hs : Uniform s) (hr : Uniform r) (f : γ → G) (g : κ → G) :
    (((W.H a.box).id * S.rear b (g ∘ r)).act
      (a.scaled q s * z v * b.scaled q r)).d₂
      ((S.shift a (f ∘ s)).act (a.scaled q s * x v) * b.scaled q r) ≤ δ := by
  have := a.finite; have := a.nonempty; have := b.finite; have := b.nonempty
  have := hs.finite; have := hr.finite
  rwₒ [← (S.iso_cross a b).push.d₂, act_cross_rear, act_cross_front,
    act_cross, act_cross, ← a.scaled_prod b q hs hr]
  exact h.both (a.prod b) v hx hz (hs.prod hr) (g ∘ Prod.snd) (f ∘ Prod.fst)

omit [BackAPI] [W.Strict] [W.TensorCompat] [Coh.Book.EncAPI] in
private theorem perturb {C : Sheet} [C.Length] [C.Complete] [C.Tensor] [C.Rectangle]
    [C.ProductLength] [C.PureRects]
    {X Y : C.Ob} {x y r t : C.NFlag} {f : C.Arr}
    (hx : x.host = X) (hy : y.host = X) (h : 0 < X.rk)
    (hr : r.host = Y) (ht : t.host = Y)
    (hf : f :ₒ X*Y ⟶ X*Y) (i : f.Iso)
    (bound : (f.act (x*r)).d₂ (y*r) ≤ δ) :
    (f.act (x*t)).d₂ (y*t) ≤ δ + 2 * r.d₂ t := by
  refine (d₂_triangle (y := f.act (x*r)) (by wt) (by wt)).trans ?_
  rwₒ [i.push.d₂, d₂_mul_left (hx.symm ▸ h), d₂_comm (x := t)]
  have d := d₂_triangle (x := f.act (x*r)) (y := y*r) (z := y*t) (by wt) (by wt)
  rw [d₂_mul_left (hy.symm ▸ h) (by wt)] at d
  linarith only [d,bound]

theorem Guard.update (h : S.Guard q x z δ)
    (hx : Family W S.sep x) (hz : S.Plain z)
    (hr : Uniform r) (g : κ → G)
    (law : Anneal (W.H S.sep) (W.H b.box) (S.rear b (g ∘ r)) Q p) :
    (S.grow b.box).Guard q (extend x b.box) (S.update b (g ∘ r) Q p z)
      (δ + 2 * (b.scaled q r).d₂ Q) := by
  intro α γ _ a s hs f v
  change S.book.Enc α at a
  have hx' := (hx.test v).host
  have hz' := (hz.test v).host
  rwₒ [Pad.update, law.tensor hz' (a.host_scaled q s), extend, S.acted_grow]
  apply (law.extend a.box_rk_pos).compare (by wt) (by wt)
  · rwₒ [d₂_mul_right _ law.rq]
    exact (h a hs f v).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (d₂_nonneg ..)))
  · have pos : 0 < (W.H a.box * W.H S.sep).rk := by
      rw [Ob.rk_mul]; exact mul_pos a.box_rk_pos law.rx
    exact perturb (by wt) (by wt) pos (b.host_scaled q r) law.hq (by wt) (by wt)
      (h.joint a b v hx' hz' hs hr f g)

/-! ### Preservation -/

theorem Plain.update (hz : S.Plain z) {g : β → G}
    (testQ : W.TestF b.box Q) (testP : W.TestF b.box p)
    (law : Anneal (W.H S.sep) (W.H b.box) (S.rear b g) Q p) :
    (S.grow b.box).Plain (S.update b g Q p z) where
  aux := hz.aux.mul b.register
  reg := by rw [sep_grow]; exact hz.reg.mul b.register
  test v := by
    have hzQ := (hz.test v).mul testQ
    rw [sep_grow, Pad.update, anneal, (hz.test v).host]
    exact (hzQ.mix (S.test_rear b hzQ g) _).add (testP.ll hz.reg.neutral)
  small v := law.inCap (hz.test v).host (hz.small v)
  mean v := (law.mean (hz.test v).host).trans (hz.mean v)

theorem aimed_update (hz : S.Plain z) {g : β → G}
    (law : Anneal (W.H S.sep) (W.H b.box) (S.rear b g) Q p)
    {d : ℕ} (w : α → Fin d → ℤ) (u : Fin d → G) (v : σ) :
    (S.grow b.box).aimed (S.update b g Q p z) a w u v =
      anneal ((W.H a.box).id * S.rear b g) Q p (S.aimed z a w u v) := by
  have hv := (hz.test v).host
  rw [aimed, shift_grow, Pad.update, ll_eq, law.tensor hv (host_anchor ..), ← ll_eq]
  exact (law.extend a.box_rk_pos).act (by wt) (by wt) (S.iso_shift ..) (S.rear_comm ..)

theorem Candidate.update (h : S.Candidate q P x z)
    (valid : P.P.Valid) (guard : S.Guard q x z δ)
    (hr : Uniform r) (g : κ → G)
    (testQ : W.TestF b.box Q) (testP : W.TestF b.box p)
    (law : Anneal (W.H S.sep) (W.H b.box) (S.rear b (g ∘ r)) Q p)
    (err : δ + 2 * (b.scaled q r).d₂ Q < 1e-21) :
    (S.grow b.box).Candidate q P (extend x b.box) (S.update b (g ∘ r) Q p z) := by
  have plain := h.plain.update b testQ testP law
  refine ⟨?_, ?_, plain, ?_, _, err, guard.update b h.reference h.plain hr g law⟩
  · rw [sep_grow]; exact h.reference.rr b.register
  · obtain ⟨b',t,hm⟩ := h.moves
    exact ⟨b', t, by rwa [movement_extend valid h.reference b.register]⟩
  · intro d hd c hc α a w hw
    change S.book.Enc α at a
    have old := h.shines hd hc a w hw
    refine ⟨hd,hc,a.register.mul plain.reg,plain.good_aimed a w,?_⟩
    intro v u hu u' hu' r t hr ht close
    rw [aimed_update a b h.plain law, aimed_update a b h.plain law]
    have host u : (S.aimed z a w u v).host = W.H a.box * W.H S.sep := by
      rw [((old.good u).test v).host, W.H_mul]
    exact ((law.extend a.box_rk_pos).call (host _) (host _) _).trans
      (old.call v hu hu' r t hr ht close)

end OAI.NumberTheory.BSD.RADCOM.C14.Pad
