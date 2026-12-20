module
public import OAI.NumberTheory.BSD.C10.Loss.Charge
public import OAI.NumberTheory.BSD.C10.Loss.Batch
public import OAI.NumberTheory.BSD.C10.DSL.Formula
public import OAI.NumberTheory.BSD.C10.Sec.Coherent
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

variable {C : Stage} [C.Tensor] {X Y Z Z' : C.Obj}

theorem map_incR_of_surjective {h : Z ⟶ₒ Z'} (hs : Surjective h)
    (U : (X ⊗ₒ Y).Cut) :
    (X.id ⊗ₕ Y.id ⊗ₕ h).map (U.incR Z) = U.incR Z' := by
  rw [Cut.incR, Cut.incR, ← (assoc_sq ..).w_map, map_tens, map_top, range_eq_top.mpr hs]
  simp

theorem comap_incR_of_injective [C.TensorFlat] {h : Z ⟶ₒ Z'} (hi : Injective h)
    (U : (X ⊗ₒ Y).Cut) :
    (X.id ⊗ₕ Y.id ⊗ₕ h).comap (U.incR Z') = U.incR Z := by
  rw [Cut.incR, Cut.incR, ← (assoc_sq ..).w_map_comap]
  simp only [id_tens_id]
  rw [comap_tens_of_injective injective_id hi, id_comap, comap_top]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.BSD.C10.Loss
variable (e : Engine) [e.Coherent]
variable {a b c d : Cfg} {q r : Pack palette}

theorem estimate_square
    {f : Face a b q} {g : Face c d q} {n : Face a c r} {k : Face b d r}
    (s : f.Square g n k)
    {h x : Exit q} (le : h ≤ x) (y : Exit r)
    (bij : Bijective (e.exit f h).lim)
    (one : (e.out h).lim.vol = 1)
    (vol : (e.sec d).lim.vol = (e.sec b).lim.vol)
    {E : e.L.Obj} (V : ((e.sec a).lim ⊗ₒ E).Cut)
    {u t U : ℝ}
    (ht : ∀ F : e.L.Obj, Capped (e.pull n y) (V.incR F) (F.vol * u) t)
    (hU : ∀ F : e.L.Obj, fee (e.pull n y) (V.incR F) = F.vol * U) :
    Estimate
      (len (e.pull f x V) - len (e.pull g x (e.pull n y V)))
      (len V - len (e.pull f x V))
      u (((e.out x).lim.vol - 1) * u) t ((e.out x).lim.vol * U) := by
  let π := (e.π le).lim
  let H := (e.out h).lim
  let K := π.ker.sub
  let p := E.id ⊗ₕ π
  let j := E.id ⊗ₕ π.ker.incl
  have hk : K.vol = (e.out x).lim.vol - 1 := by
    rw [show K.vol = len π.ker from π.ker.vol_sub]
    have hsur : π.range = ⊤ := Obj.Hom.range_eq_top.mpr (e.π_lim_surj le)
    have rank := π.rank ⊤
    rw [top_inf_eq, Obj.Hom.map_top, hsur, Obj.len_top, Obj.len_top, one] at rank
    cash only [rank]
  have ex (A : e.L.Obj) : (A.id ⊗ₕ j).LExact (A.id ⊗ₕ p) :=
    (π.lexact_ker.id_tens E.flat).id_tens A.flat
  have head : Bijective (((e.sec a).lim.id ⊗ₕ p) ∘ₒ e.exitRLim f x E) := by
    unfold p π
    rw [e.π_exitRLim]
    exact e.exitRLim_bijective _ _ bij _
  have hp : ((e.sec a).lim.id ⊗ₕ p).map (V.incR _) = V.incR H :=
    Obj.Hom.map_incR_of_surjective (e.π_lim_surj le) _
  have hj : ((e.sec a).lim.id ⊗ₕ j).comap (V.incR _) = V.incR K :=
    Obj.Hom.comap_incR_of_injective π.ker.incl_injective _
  rw [← hU, ← hk]
  have hf : Injective (e.exitRLim f x E) := fun _ _ hab => head.1 (congrArg ((e.sec a).lim.id ⊗ₕ p) hab)
  have rank : len V = len (((e.sec a).lim.id ⊗ₕ p).map (V.incR _)) := by
    rw [hp, Obj.Cut.len_incR, one, mul_one]
  rw [rank, Engine.pull.eq_def e g, ← e.pull_incR]
  refine increment _ _ (ex _) (ex _) head
    (e.exitRLim_inj_square s hf) ?_
    _ _ _ (e.pull_inf n y)
    (e.pull_comap n y p) (e.pull_comap n y j)
    (e.range_exitRLim_le_pull s.flip y x E) _ _ _ _ ?_ ?_
  · rw [TensorVol.vol_tens, TensorVol.vol_tens, vol]
  · rw [hp]
    simpa only [H, one, one_mul] using ht H
  · rw [hj]; exact ht _

end OAI.NumberTheory.BSD.C10.Loss

namespace OAI.NumberTheory.BSD.C10.Batch
variable (e : Engine) [e.Coherent]

private theorem inj_composite {a b c : Cfg} {p q r : Pack palette}
    {f : Face a b p} {g : Face b c q} {h : Face a c r} {j k}
    (s : f.Composite g h j k) (z : Exit r)
    (hf : Injective (e.exit f (z.res j)).lim)
    (hg : Injective (e.exit g (z.res k)).lim) :
    Injective (e.exit h z).lim := by
  obtain ⟨u, hu⟩ := e.out_split (z := z) s.partitioned rfl rfl
  suffices inj : Injective ((e.sec a).id.tens u.hom |>.comp (e.exit h z)).lim from
    fun _ _ hab => inj (congrArg ((e.sec a).id.tens u.hom).lim hab)
  rw [hu s]
  dsimp only [extproj]
  exact (Obj.assoc ..).injective.comp ((Obj.Hom.tens_injective hf injective_id).comp hg)

variable (C : Cfg) (D : ℝ)

theorem inj_of_singles (I : Idx) (u : I ↪ C.A) (l : I → ℝ)
    (hs : ∀ i, Injective (e.exit (face C .unit (single (u i)) D) (exit .unit D (l i))).lim) :
    Injective (e.exit (face C I u D) (exitPi I D l)).lim := by
  induction I using Loss.idx_induction with
  | emp I hi =>
    have eq : exitPi I D l = Exit.full e.a (pack I D) :=
      Exit.ext (funext fun v => (hi.false v.1).elim) (funext fun i => Empty.elim i)
    rw [eq]
    exact e.full_lim_inj _
  | step I J g j part ih =>
    refine inj_composite e (composite C J .unit I u D g j part) _ ?_ ?_
    · rw [res_exitPi]
      exact ih _ _ fun i => hs (g i)
    · exact e.exit_lim_inj_square (square_split C J .unit I u D g j part).flip (hs (j ()))

end OAI.NumberTheory.BSD.C10.Batch

namespace OAI.NumberTheory.BSD.C10.Loss
open Batch

variable (e : Engine) [e.Coherent] (C : Cfg)
    (K : Idx) (v : K ↪ C.A)
    {D l : ℝ}
    {E : e.L.Obj} (V : ((e.sec C).lim ⊗ₒ E).Cut)

/-- Normalized loss from adding a subbatch. -/
@[expose] def decrease (D l : ℝ) (I : Idx) (f : I ↪ K) : ℝ :=
  let m := (e.sec C).lim.vol
  len V / m - len (e.pull (face C I (f.trans v) D) (exit I D l) V) / m

/-- Head and section laws for all subbatches. -/
structure Normal (D : ℝ) : Prop where
  pos : 0 < (e.sec C).lim.vol
  vol (I : Idx) (f : I ↪ K) : (e.sec (Batch.add C I (f.trans v) D)).lim.vol = (e.sec C).lim.vol
  inj (I : Idx) (f : I ↪ K) :
    Injective (e.exit (face C I (f.trans v) D) (exit I D 1)).lim

variable (hD : 0 < D) (normal : Normal e C K v D)

private theorem vol_out (I : Idx) (hD : 0 < D) {r : ℝ} (hr : 0 ≤ r) (hf : r ≤ e.a*D) :
    (e.out (exit I D r)).lim.vol = r ^ Fintype.card I :=
  (e.out_lim_vol (exit_fits I hD hf)).trans (exit_weight I D hr e.a)

include hD normal

private theorem bij (h : 1 ≤ e.a*D) (I : Idx) (f : I ↪ K) :
    Bijective (e.exit (face C I (f.trans v) D) (exit I D 1)).lim := by
  have inj := normal.inj I f
  refine ⟨inj, Obj.Hom.range_eq_top.mp (eq_of_len_eq le_top
    ((Obj.Hom.len_map_of_injective inj ⊤).trans ?_))⟩
  dsimp only [extproj]
  rw [Obj.len_top, Obj.len_top, TensorVol.vol_tens, vol_out e I hD zero_le_one h,
    one_pow, mul_one]
  exact normal.vol I f

private theorem empty (h : 1 ≤ e.a*D) (I : Idx) (f : I ↪ K) (hi : IsEmpty I) :
    decrease e C K v V D l I f = 0 := by
  have eq : exit I D l = exit I D 1 :=
    Exit.ext (funext fun v => (hi.false v.1).elim) (funext fun i => Empty.elim i)
  have bw := e.exitRLim_bijective _ _ (bij e C K v hD normal h I f) E
  rw [decrease, eq, Engine.pull]
  rw [← Obj.Hom.len_map_of_injective bw.1 (Obj.Hom.comap _ _),
    Obj.Hom.map_comap_of_surjective bw.2, Obj.Cut.len_incR,
    vol_out e I hD zero_le_one h, one_pow, mul_one, sub_self]

/-- Fee hypotheses from one-shot pressures. -/
structure Prices (D l : ℝ) (u U : K → ℝ) (t : ℝ) : Prop where
  low (i : K) (F : e.L.Obj) :
    Capped (e.pull (face C .unit (single (v i)) D) (exit .unit D l))
      (V.incR F) (F.vol * ((e.sec C).lim.vol * u i)) t
  high (i : K) (F : e.L.Obj) :
    fee (e.pull (face C .unit (single (v i)) D) (exit .unit D l)) (V.incR F) =
      F.vol * ((e.sec C).lim.vol * U i)

private theorem step
    (hl : 1 ≤ l) (hf : l ≤ e.a*D)
    {u U : K → ℝ} {t : ℝ} (prices : Prices e C K v V D l u U t)
    (I J : Idx) (g : J ↪ I) (j : Unit ↪ I) (part : Partition g j) (f : I ↪ K) :
    let b := decrease e C K v V D l
    let L := l ^ Fintype.card J
    let i := f (j ())
    Estimate (b I f - b J (g.trans f)) (b J (g.trans f))
      (u i) ((L-1) * u i) t (L * U i) := by
  intro b L i
  have out : (e.out (exit J D l)).lim.vol = L :=
    vol_out e J hD (zero_le_one.trans hl) hf
  apply estimate_of_mul normal.pos
  have norm (J : Idx) (k : J ↪ K) :
      (e.sec C).lim.vol * b J k =
        len V - len (e.pull (face C J (k.trans v) D) (exit J D l) V) := by
    dsimp only [b, decrease]
    rw [← sub_div, mul_div_cancel₀ _ normal.pos.ne']
  rw [mul_sub, norm, norm, sub_sub_sub_cancel_left,
    e.pull_composite (composite C .unit J I _ D j g part.symm),
    res_exit, res_exit,
    mul_left_comm _ (L - 1), mul_left_comm _ L, ← out]
  exact estimate_square e (square_split C J .unit I (f.trans v) D g j part)
    (monotone_exit J D hl) (exit .unit D l)
    (bij e C K v hD normal (hl.trans hf) J (g.trans f))
    ((vol_out e J hD zero_le_one (hl.trans hf)).trans (one_pow _))
    ((normal.vol I f).trans (normal.vol J (g.trans f)).symm)
    V (prices.low i) (prices.high i)

end OAI.NumberTheory.BSD.C10.Loss

namespace OAI.NumberTheory.BSD.C10.Loss
open Batch

theorem joint
    (e : Engine) [e.Coherent] (C : Cfg)
    (I : Idx) {N : ℕ} (v : (I × Fin N) ↪ C.A)
    {E : e.L.Obj} (V : ((e.sec C).lim ⊗ₒ E).Cut)
    {D A δ : ℝ} (hD : 0 < D) (hN : 0 < N)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hfit : 1 + A/N ≤ e.a*D)
    (normal : Normal e C (.of (I × Fin N)) v D)
    (F G : I → ℝ) (hFG : ∀ i, F i ≤ G i)
    (u : ℝ) (hu : 0 ≤ u)
    (prices : Prices e C (.of (I × Fin N)) v V D (1 + A/N)
      (fun i => δ/N * F i.1) (fun i => δ/N * G i.1) (δ/N * u)) :
    let K := Idx.of (I × Fin N)
    let l := 1 + A/N
    let pulled := e.pull (face C K v D) (exit K D l) V
    Budget (len V / (e.sec C).lim.vol - len pulled / (e.sec C).lim.vol)
      (δ * ∑ i, F i)
      (δ * ((∑ i, F i) + Real.exp (Fintype.card I * A) * ((∑ i, G i) - ∑ i, F i)))
      (Fintype.card I * δ * u) := by
  intro K l pulled
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  exact copies I hN hA hδ (decrease e C K v V D l) F G hFG u hu
    (empty e C K v V hD normal (hl.trans hfit))
    (step e C K v V hD normal hl hfit prices)

end OAI.NumberTheory.BSD.C10.Loss
