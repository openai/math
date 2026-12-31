module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Day.Orchard
public import OAI.NumberTheory.Langlands.Jensen.MarkW
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.Row.Chirp
import OAI.NumberTheory.Langlands.Rack.SignedOps

/-! Moving through-columns are lit under the marked-window hypothesis. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open BLine Cyc Filter FundamentalCurve Rack Row FB Hum

lemma room {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    {U S : Set (BLine K)} (o : IsOpen U) (h : S ⊆ U) {w} (hw : HarmOn S w)
    (p : ∀ z ∈ S, 0 < extend w z) :
    ∃ V, S ⊆ V ∧ V ⊆ U ∧ IsOpen V ∧ HarmOn V w ∧ ∀ z, pt z ∈ V → 0 < w z := by
  refine ⟨{z | z ∈ U ∧ HarmAt z w ∧ 0 < extend w z},
    fun z hz => ⟨h hz, hw _ hz, p _ hz⟩, fun _ hz => hz.1, isOpen_iff_mem_nhds.mpr ?_,
    fun _ hz => hz.2.1, ?_⟩
  · rintro z ⟨hz, hw, hp⟩
    exact (o.eventually_mem hz).and (hw.eventually.and (hw.continuousAt.eventually (lt_mem_nhds hp)))
  · rintro z ⟨_, hw, hp⟩
    rwa [← hw.extend_pt]


namespace Recording

open CategoryTheory.Langlands

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {p : ℕ} [Fact p.Prime] {g : TFun B.R.N (FB C)}
variable (r : Recording L (g.seq (genT C)).wireSys p)
variable (W : Set (BLine (K p)) → Gens (system C) (K p) → Prop)

lemma day
    (o : ∀ U c, W U c → IsOpen U)
    (s : K p → L.unary.Emb (g.seq (genT C)).wireSys) (hs : ∀ z, s z.val = r.swing z)
    (jump : ∀ {Y} (k : L.unary.pred Y) ε, 0 < ε → ∃ r > (0:ℝ),
      ∀ ⦃z z'⦄, Good z → Good z' → ∀ ⦃d : ℝ⦄, 0 < d → Contact (r*d) z z' →
      dist (genRed d (s z k : Sb (gen C (g Y)))) (genRed d (s z' k)) ≤ ε*d)
    (mark : ∀ U c, W U c → ∀ V, V ⊆ U → IsOpen V → ∀ d, Jensen.Height V d →
      ∀ {Y} (k : L.unary.pred Y),
        Jensen.MarkW V c (fun z => genRed (d z) (s z k : Sb (gen C (g Y))))) :
    r.Day W := by
  rintro Y hy b lo hi ⟨hl,k,hk⟩
  let y (z) : hy.row.Burst := (s z).flag b
  have geo (z) : dist (y z) 0 = dist b 0 := by
    have ez : (s z).flag (0 : L.unary.Flag Y) = 0 := (s z).spec.flag_zero
    exact (congrArg (dist (y z)) ez.symm).trans ((s z).isometry_flag.dist_eq ..)
  have pos : 0 < hi-lo := sub_pos.mpr hl
  have hp := hy.row.dim_pos
  have chirp (z) {t} (ht : 0 ≤ t) := hy.row.chirp (y z) (s z k) hl (fun u => by
    unfold y
    rw [WireSys.Emb.ge_flag, hk]
    split_ifs <;> simp) ht
  refine ⟨fun z => hy.row.flare (y z), ⟨⟨?_,?_⟩,?_⟩, fun z => ?_⟩
  · refine ⟨dist b 0 / √hy.row.dim, ?_⟩
    intro z _ t ht
    rw [← hy.row.flare_begin (y z), hy.row.dist_flare _ ht.le le_rfl, sub_zero,
      abs_of_pos ht, geo, mul_comm]
  · intro ε he
    obtain ⟨d, hd, hj⟩ := jump k (ε * hy.row.dim / (hi-lo)) (by positivity)
    refine ⟨d * (hi-lo), by positivity, ?_⟩
    intro z z' hz hz' t ht hc
    rw [show d * (hi-lo) * t = d * (t * (hi-lo)) by ring] at hc
    rw [chirp z ht.le, chirp z' ht.le]
    have pt := mul_pos ht pos
    refine (hy.row.chirp_gap pt.le ..).trans
      ((mul_le_mul_of_nonneg_left (hj hz hz' pt hc) (inv_nonneg.mpr hp.le)).trans ?_)
    rw [zero_add]
    exact le_of_eq (by field_simp)

  · intro U c hw B hB w hw' hw0 T
    obtain ⟨V, hb, hv, ov, harm, pp⟩ := room (o _ _ hw) hB hw' hw0
    have md : Jensen.Height V (fun z => w z * (hi-lo)) :=
      ⟨by simpa [mul_comm] using harm.const_mul (hi-lo),
        fun z hz => (mul_pos (pp z hz) pos).le⟩
    have mk := (mark U c hw V hv ov _ md k hy).mark hb T
    apply Mark.signed
    have sh : HarmOn B.set (fun z => w z * hi) := by simpa [mul_comm] using hw'.const_mul hi
    convert mk.shift (T.harm_mem sh) using 1
    funext z
    exact chirp z (pp _ (hb z.property)).le
  · rw [← hs]
    exact Flaring.refl (y _)

end Recording
end OAI.NumberTheory.Langlands.ArithmeticShtukas
