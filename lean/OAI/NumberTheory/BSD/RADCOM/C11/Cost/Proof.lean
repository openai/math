module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Statement
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.API
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.EnergyAPI
import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Hilbert
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

/-!
# Mixed charge comparison

Evaluating cell charges on the label realizes exactly Hilbert
space payments: flagged degrees give pairings with the weight;
flag pairings themselves are weight pairings. The energy side
after charging uses the scored energy identity.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Cost

open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Sheet Energy
open scoped RealInnerProductSpace

noncomputable section

variable {α : Type} [MeasurableSpace α]
variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {L : Label X.End α}

private abbrev lat (X : C.Ob) := Set.Iic X.full

private abbrev onX {V : Type*} (X : C.Ob) (d : Deg C.Cut V) : Deg (lat X) V :=
  d.comap Subtype.val

private def evt (L : Label X.End α) (s : Set α) : lat X :=
  ⟨L.cut s,L.cut_le_full s⟩

private def flag (L : Label X.End α) (u : Cell α) : F (lat X) :=
  shift (indic (evt L u.s)) u.c

private theorem pair_flag (L : Label X.End α) (u v : Cell α) :
    pair (flag L u) (flag L v) = ⟪u.weight L.law,v.weight L.law⟫ := by
  have m {s} (ms : MeasurableSet s) : len (L.cut s) = L.law.real s :=
    (L.len_cut s).trans (L.len_proj ms)
  have t : total (lat X) = L.law.real Set.univ := by
    rw [←m MeasurableSet.univ,L.cut_univ]; rfl
  rw [flag,flag,pair_shift_left,pair_shift_right,pair_indic,len_indic,len_shift,len_indic,
    rate_F,t]
  change len (L.cut u.s ⊓ L.cut v.s) + v.c * len (L.cut u.s) +
      u.c * (len (L.cut v.s) + _ * v.c) = _
  rw [←L.cut_inter u.ms v.ms,m (u.ms.inter v.ms),m u.ms,m v.ms]
  simp only [Cell.weight,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,unit_inner_unit,Set.inter_univ,Set.univ_inter]
  ring

private theorem empty_energy [IsEmpty α] {d : Deg (lat X) ℝ} (hd : d.EBase)
    (f : Room L.law) :
    d.energy = (sqHalf f : EReal) := by
  have z : X.full = ⊥ := by rw [←L.cut_univ,show (Set.univ : Set α) = ∅ from Set.ext (fun x => isEmptyElim x),L.cut_empty]
  have h (U : lat X) : U = ⊥ := Subtype.ext <| le_bot_iff.mp <| U.property.trans z.le
  have e : d = 0 := Deg.ext
    (fun U => by rw [h U]; exact iff_of_true hd.bot trivial)
    (fun U => by rw [h U]; exact hd.deg_bot)
  rw [e,Deg.energy_zero]
  have : f = 0 := Lp.ext (Filter.Eventually.of_forall fun x => isEmptyElim x)
  simp [this,sqHalf]

variable {ι : Type} [Fintype ι]

private def charged (L : Label X.End α) (D : Deg C.Cut ℝ) (u : ι → Cell α)
    (a : ι → ℝ) : Deg C.Cut ℝ :=
  D.plus fun U =>
    (∑ i, a i * len (U ⊓ L.cut (u i).s)) + (∑ i, a i * (u i).c) * len U

private theorem charged_on (L : Label X.End α) (D : Deg C.Cut ℝ)
    (u : ι → Cell α) (a : ι → ℝ) :
    onX X (charged L D u a) =
      (onX X D).charges (fun i => flag L (u i)) a := by
  refine Deg.ext (fun _ => .rfl) fun U => ?_
  change D.deg U +
      ((∑ i, a i * len (U.val ⊓ L.cut (u i).s)) + (∑ i, a i * (u i).c) * len U.val)
    = D.deg U + ∑ i, pair (flag L (u i)) (indic U) * a i
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [flag,pair_shift_left,pair_indic,len_indic,inf_comm (evt ..)]
  change _ = (len (U.val ⊓ L.cut (u i).s) + (u i).c * len U.val) * _
  ring

private theorem charged_energy [C.Ab] [Label.Scored.API] [Label.Scored.EnergyAPI]
    {D : Deg C.Cut ℝ} (hd : (onX X D).EBase) (host : ∀ {U}, D.Reg U → U ≤ X.full)
    {f : α → ℝ} (hs : L.Scored D f) {g : Room L.law} (hg : g =ᵐ[L.law] f)
    (u : ι → Cell α) (a : ι → ℝ) (ha : 0 ≤ a) :
    ((onX X D).charges (fun i => flag L (u i)) a).energy =
      (sqHalf (g + put L.law u a) : EReal) := by
  let G := g + put L.law u a
  have hd' := hd.charges (fun i => flag L (u i)) ha
  cases isEmpty_or_nonempty α
  · exact empty_energy hd' G
  rw [←charged_on] at hd' ⊢
  have hl : D.Law := (Deg.law_comap_Iic_iff @host).mp hd.toLaw
  have hl' : (charged L D u a).Law := (Deg.law_comap_Iic_iff (d := charged L D u a) @host).mp hd'.toLaw
  let F (x : α) :=
    f x + (∑ i, (u i).s.indicator (fun _ => a i) x) + ∑ i, a i * (u i).c
  have sc : L.Scored (charged L D u a) F :=
    hs.charges hl (fun i => (u i).ms) ha _
  have hG : G =ᵐ[L.law] F := by
    refine (Lp.coeFn_add _ _).trans ((hg.add (put_rep _ u a)).trans ?_)
    exact Filter.Eventually.of_forall fun _ => (add_assoc _ _ _).symm
  refine (sc.energy_of_memLp hl' ((Lp.memLp G).ae_eq hG)).trans (congrArg _ ?_)
  rw [sqHalf,L2.inner_def,←integral_div]
  apply integral_congr_ae
  filter_upwards [hG] with x hx
  change F x ^ 2 / 2 = ⟪G x,G x⟫ / 2
  rw [hx,Real.inner_apply,sq]


variable {B : Blocks} {v : Dims B} {d : Deg C.Cut (Form v)}

private theorem flag_fee (hd : (onX X d).EBase) (hr : ∀ E, d.Reg (L.cut E))
    (A : Form v) (f : α → ℝ) (hf : MemLp f 2 L.law)
    (h : ∀ {E}, MeasurableSet E → (d.test A).deg (L.cut E) = ∫ x in E, f x ∂L.law)
    (u : Cell α) :
    A.dot ((onX X d).fd (flag L u)) = ⟪u.weight L.law, hf.toLp f⟫ := by
  have r : (onX X d).Reg (evt L u.s) := hr _
  have e {E} (me : MeasurableSet E) :
      ⟪unit L.law me,hf.toLp f⟫ = A.dot (d.deg (L.cut E)) := by
    rw [unit_inner]
    refine Eq.trans ?_ (h me).symm
    apply setIntegral_congr_ae me
    filter_upwards [hf.coeFn_toLp] with x hx
    exact fun _ => hx
  rw [flag,hd.fd_shift (hd.adm_indic r),hd.fd_indic,map_add,map_smul,Cell.weight,
    inner_add_left,real_inner_smul_left,e,e,L.cut_univ]
  rfl

private theorem cost_eq {l r b : α → ℝ} (sl : MemLp l 2 L.law)
    (sr : MemLp r 2 L.law) (sb : MemLp b 2 L.law) (k : ℝ) :
    (∫ x, l x * r x - k * b x ^ 2 ∂L.law) =
      ⟪sl.toLp l,sr.toLp r⟫ - k * ⟪sb.toLp b,sb.toLp b⟫ := by
  have eq {f g : α → ℝ} (hf : MemLp f 2 L.law) (hg : MemLp g 2 L.law) :
      ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x * g x ∂L.law := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy]
  simp_rw [eq,sq]
  rw [integral_sub,integral_const_mul]
  · exact sl.integrable_mul sr
  · exact (sb.integrable_mul sb).const_mul _

variable [Label.Scored.API] [Label.Scored.EnergyAPI]

private theorem result [C.Ab] {p q : Probe v} {l r b : α → ℝ}
    (s : CostCert L d p q l r b) {e : ℝ}
    (cb : CrossBound (onX X d) p q e) :
    e ≤ ∫ x, l x * r x - p.k q * b x ^ 2 ∂L.law := by
  rw [cost_eq s.sl s.sr s.sb]
  apply recover
  intro j _ u a c z h
  let d' := onX X d
  let f (i : j) := flag L (u i)
  have hr (E) : d.Reg (L.cut E) := s.scored.reg E
  have reg (i) : d'.FinReg (f i) :=
    SimpleOn.shift (s.base.finReg_indic (show d'.Reg (evt L _) from hr _)) _
  let m (i) := d'.fd (f i)
  let g i i' := pair (f i) (f i')
  let l' := s.sl.toLp l
  let r' := s.sr.toLp r
  let b' := s.sb.toLp b
  have gp (i i') : g i i' = ⟪(u i).weight L.law,(u i').weight L.law⟫ :=
    pair_flag ..
  have mix (i) : (p.xy q).dot (m i) = ⟪(u i).weight L.law,b'⟫ :=
    flag_fee s.base hr _ b s.sb s.cross _
  have h0 := cb reg h
  let D := d.test (p.sq+q.sq)
  change ((e + (payment 0 m g (p.sq,a) (q.sq,c) -
      p.k q * payment 0 m g (p.xy q,z) (p.xy q,z)) : ℝ) : EReal) ≤
        ((onX X D).charges (fun i => flag L (u i)) (a+c)).energy at h0
  have hd : (onX X D).EBase := s.base.test (add_nonneg p.sq_nonneg q.sq_nonneg)
  have hg : (l'+r' : Room L.law) =ᵐ[L.law] (l+r) :=
    (Lp.coeFn_add _ _).trans (s.sl.coeFn_toLp.add s.sr.coeFn_toLp)
  rw [payment_eq _ _ l' r' m g u
      (fun i => flag_fee s.base hr _ l s.sl s.left (u i))
      (fun i => flag_fee s.base hr _ r s.sr s.right (u i)) gp a c,
    payment_eq _ _ b' b' m g u mix mix gp z z,
    charged_energy hd s.host s.scored hg u _ (add_nonneg h.left h.right),
    put_add,EReal.coe_le_coe_iff] at h0
  exact h0

public theorem bound : CostBound where
  bound s _ cb := result s cb

end
end OAI.NumberTheory.BSD.RADCOM.C11.Cost
