module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.StockCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Line.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields

/-!
# Visits

Ordinary algebraic locations ("posts") or tangential at the cusp;
evaluation of stock functions on the corresponding branch.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Plate RS Filter _root_.Topology Topology Common.TruncPath

@[ext]
structure Post (B : Latch) (t : Tip B.U) where
  pt : Univ t.base
  known : Line.z pt ∈ Plate.alg

inductive Visit (B : Latch) (t : Tip B.U)
  | city (p : Post B t)
  | cusp

variable {B : Latch} {t : Tip B.U}

namespace Post

abbrev coord (p : Post B t) := Line.z p.pt

@[expose] def aux (a : Arc t.base B.one) : Post B t :=
  ⟨⟨_,a⟩,one_mem _⟩

lemma coord_aux (a : Arc t.base B.one) : (aux a).coord = 1 := rfl

instance : MulAction (Loop t.base) (Post B t) where
  smul γ p := ⟨γ • p.pt,p.known⟩
  one_smul _ := Post.ext (one_smul _ _)
  mul_smul _ _ _ := Post.ext (mul_smul _ _ _)

lemma pt_smul (γ : Loop t.base) (p : Post B t) : (γ • p).pt = γ • p.pt := by rfl

@[simp] lemma coord_smul (γ : Loop t.base) (p : Post B t) : (γ • p).coord = p.coord := by rfl

end Post

/- Ordinary motions and jets at any lift. -/

private lemma exists_road (u : Univ t.base) :
    ∃ f : ℂ → Univ t.base, f 0 = u ∧
      ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt f z ∧ Line.z (f z) = Line.z u + z := by
  obtain ⟨e,hu,he⟩ := Line.local_z u
  rw [he]
  let r := fun z => e u + z
  have r0 : r 0 = e u := add_zero _
  have cr : Continuous r := by fun_prop
  refine ⟨e.symm ∘ r, by rw [Function.comp_apply,r0,e.left_inv hu],?_⟩
  have hr : r 0 ∈ e.target := r0.symm ▸ e.map_source hu
  filter_upwards [cr.continuousAt (e.open_target.mem_nhds hr)] with z hz
  exact ⟨(e.continuousAt_symm hz).comp cr.continuousAt,e.right_inv hz⟩

def road (u : Univ t.base) := (exists_road u).choose

lemma road_zero (u : Univ t.base) : road u 0 = u := (exists_road u).choose_spec.1

lemma road_motion (u : Univ t.base) :
    ∀ᶠ z in 𝓝 (0:ℂ), ContinuousAt (road u) z ∧ Line.z (road u z) = Line.z u + z :=
  (exists_road u).choose_spec.2

namespace Stock

variable (S : Stock B t)

lemma eval_z (u) : S.eval u S.X.z = Line.z u := S.X.rustle_z ..

lemma eval_C (u) (x) : S.eval u (S.X.C x) = B.σ x := S.X.rustle_C ..

lemma continuous_eval (s) : Continuous (fun u => S.eval u s) :=
  continuous_ringHom_iff.mp (S.X.continuous_rustle _) _

lemma bud {f : ℂ → Univ t.base} {w}
    (hc : ∀ᶠ z in 𝓝 w, ContinuousAt f z)
    (hz : ∀ᶠ z in 𝓝 w, Line.z (f z) = Line.z (f w) + (z-w)) :
    S.X.Bud (fun z => S.eval (f z)) w where
  cont := hc.mono fun _ h => (S.X.continuous_rustle _).continuousAt.comp h
  const := Eventually.of_forall (by intros; rw [S.eval_C,S.eval_C])
  offset := by simpa only [S.eval_z]

lemma road_bud (u) : S.X.Bud (fun z => S.eval (road u z)) 0 :=
  S.bud ((road_motion u).mono fun _ h => h.1)
    ((road_motion u).mono fun _ h => by rw [road_zero,sub_zero,h.2])

lemma deck_D_iter (g) (s) (j : ℕ) :
    S.deck g (S.X.D^[j] s) = S.X.D^[j] (S.deck g s) := by
  induction j <;> simp_all only [Function.iterate_succ_apply',S.deck_D,
    Function.iterate_zero_apply]

@[expose] def jet (u : Univ t.base) (s) (j : ℕ) :=
  S.eval u (S.X.D^[j] s) / j.factorial

lemma jet_zero (u s) : S.jet u s 0 = S.eval u s := by simp [jet]

lemma jet_smul (γ : Loop t.base) (u s j) :
    S.jet (γ • u) s j = S.jet u (S.deck (S.mon γ)⁻¹ s) j := by
  rw [jet,S.eval_smul,S.deck_D_iter]; rfl

@[fun_prop] lemma continuous_jet (s j) : Continuous (fun u => S.jet u s j) :=
  (S.continuous_eval _).div_const _

end Stock

@[expose] def Visit.center : Visit B t → ℂ
  | .city p => p.coord
  | .cusp => 0

namespace Stock
variable (S : Stock B t)

@[expose] def ram : Visit B t → ℕ+
  | .city _ => 1
  | .cusp => S.size

@[expose] def locate : Visit B t → ℂ → Univ t.base
  | .city p => road p.pt
  | .cusp => fun z => t.mark ((S.size:ℕ)*qlog z)

abbrev page (V : Visit B t) (z) := S.eval (S.locate V z)

/-- Evaluation of function on the branch. -/
@[expose] def verse (V : Visit B t) (s : S.X.S) (z : ℂ) :=
  S.page V z s

/-- Evaluation of jet on the branch. -/
@[expose] def staff (V : Visit B t) (s : S.X.S) (j : ℕ) (z : ℂ) :=
  S.jet (S.locate V z) s j

variable (V : Visit B t)

lemma verse_add (s t) : S.verse V (s+t) = S.verse V s + S.verse V t :=
  funext fun _ => map_add ..

lemma verse_mul (s t) : S.verse V (s*t) = S.verse V s * S.verse V t :=
  funext fun _ => map_mul ..

lemma staff_zero (s) : S.staff V s 0 = S.verse V s :=
  funext fun _ => S.jet_zero ..

lemma staff_eq (s j) : S.staff V s j = (j.factorial:ℂ)⁻¹ • S.verse V (S.X.D^[j] s) :=
  funext fun _ => div_eq_inv_mul ..

lemma page_C (z a) : S.page V z (S.X.C a) = B.σ a := S.eval_C ..

lemma page_z : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    S.page V z S.X.z = V.center + z ^ (S.ram V : ℕ) := by
  simp_rw [page,S.eval_z]
  cases V with
  | city p =>
    simpa only [ram, PNat.one_coe, pow_one] using!
      ((road_motion p.pt).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2
  | cusp =>
    rw [Visit.center]
    filter_upwards [eventually_mem_nhdsWithin, qlog_tendsto.eventually
      (high_im (t.root S.size).floor)] with z hz ht
    rw [locate,Line.z,t.proj_mark ((t.im_mul S.size).mpr ht), qexp_nat_mul,
      qexp_qlog hz, zero_add]; rfl

variable (p : Post B t)

lemma page_bud : S.X.Bud (S.page (.city p)) 0 := S.road_bud _

lemma page_city_zero : S.page (.city p) 0 = S.eval p.pt := by
  rw [page,locate,road_zero]

lemma staff_city_zero (s j) : S.staff (.city p) s j 0 = S.jet p.pt s j := by
  rw [staff,locate,road_zero]

lemma verse_city_analytic (s) : AnalyticAt ℂ (S.verse (.city p) s) 0 :=
  (S.page_bud p).analytic s

lemma page_qexp (w : ℂ) (hw : t.floor < ((S.size:ℕ)*w).im) :
    S.page .cusp (qexp w) = S.eval (t.mark ((S.size:ℕ)*w)) := by
  obtain ⟨n,hn⟩ := (qexp_eq ..).mp (qexp_qlog (qexp_ne w))
  simp only [page,locate]
  rw [hn,mul_add,show ((S.size:ℕ):ℂ)*n = ((((S.size:ℕ):ℤ)*n:ℤ):ℂ) by push_cast; rfl,
    t.mark_add_int hw]
  apply RingHom.ext
  intro s
  rw [S.eval_smul,map_zpow,zpow_mul,zpow_natCast,S.pow_size,one_zpow,inv_one,S.deck_one]

lemma verse_qexp (s) (w : ℂ) (hw : t.floor < ((S.size:ℕ)*w).im) :
    S.verse .cusp s (qexp w) = S.eval (t.mark ((S.size:ℕ)*w)) s := by
  rw [verse,S.page_qexp w hw]

lemma staff_qexp (s j) (w : ℂ) (hw : t.floor < ((S.size:ℕ)*w).im) :
    S.staff .cusp s j (qexp w) = S.jet (t.mark ((S.size:ℕ)*w)) s j := by
  rw [staff_eq,Pi.smul_apply,S.verse_qexp _ w hw, jet, div_eq_inv_mul]
  rfl

lemma high_size : ∀ᶠ w in high, t.floor < (((S.size:ℕ):ℂ)*w).im := by
  simp_rw [Tip.im_mul]
  exact high_im _

lemma verse_of_eval (T : Stock B t) (s y)
    (h : ∀ u, S.eval u s = T.eval u y)
    (q : ℕ) (he : (S.ram V:ℕ) = (T.ram V:ℕ)*q) :
    S.verse V s =ᶠ[𝓝[≠] 0] fun z => T.verse V y (z^q) := by
  cases V
  · simp [ram] at he
    subst q
    exact Eventually.of_forall fun _ => by simp only [pow_one]; exact h _
  simp only [ram] at he
  rw [← qexp_high,EventuallyEq, eventually_map]
  filter_upwards [S.high_size] with w hw
  have e : (T.size:ℕ) * (q*w) = (S.size:ℕ)*w := by rw [he,Nat.cast_mul,mul_assoc]
  rw [S.verse_qexp _ w hw, ← qexp_nat_mul, T.verse_qexp _ _ (by rwa [e]), e,h]

lemma verse_turn (s) (w : ℂ) (n : ℤ) (he : (S.size:ℕ)*w = n) :
    (fun z => S.verse .cusp s (z * qexp w)) =ᶠ[𝓝[≠] 0]
      S.verse .cusp (S.deck (S.mon t.turn ^ n)⁻¹ s) := by
  rw [← qexp_high, EventuallyEq, eventually_map]
  filter_upwards [S.high_size] with x hx
  have h : t.floor < ((S.size:ℕ)*(x+w)).im := by rw [mul_add,he]; simpa using hx
  rw [← qexp_add,S.verse_qexp _ _ h,S.verse_qexp _ _ hx,mul_add,he,t.mark_add_int hx,
    S.eval_smul,map_zpow]

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
