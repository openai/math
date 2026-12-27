module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.License
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Stereo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Atlas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Lens

/-!
# Tone to matrix

Use the license on every traversal and assemble:
wavelets on the matrix, sharp values on the disks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Rope Windows Cassette Real

variable {I : Type} {B : Basin} {p : FleetPlan B} {Y : Primary}

namespace License

variable (l : License p Y)

lemma cell_vista (d y n x x') :
    cell ((p d n).vista ⟨Y,y⟩) x x' = ∑ t, (l.ray d y n x x' t).beam := by
  rw [l.beam]
  simp -proj [cell, Panorama.vista]

variable {d : I → Port} {n : I → ℤ}

lemma tags (d : I → Port) :
    ExpLin (reach d) (fun i => Fintype.card (d i).Tags) :=
  (Long.Horizon.lin_tags.comp _).expLin

include l in
lemma pulse (h : Season d n) (y : ∀ i, P4.Entry (d i).S Y)
    (x x' : ∀ i, Center (n i)) :
    Wavelet (reach d) (reach d) (fun i => 0.08 * reach d i)
      (fun i => 2 * reach d i) 1
      (fun i => (cell ((p (d i) (n i)).vista ⟨Y,y i⟩) (x i) (x' i)).mat) := by
  simp only [l.cell_vista, MatSystem.mat_sum]
  refine Wavelet.sum_nonempty ?_ (by simpa [Nat.card_eq_fintype_card] using (tags d).moderate) ?_
  · exact fun i => ⟨⟨0,Nat.ceil_pos.mpr (by linarith [(d i).large])⟩⟩
  let e := fun t : Σ i, (d i).Tags => t.1
  have he : Season (d ∘ e) (n ∘ e) := fun i => h (e i)
  exact (l.tone he (fun t => y (e t)) (fun t => x (e t)) (fun t => x' (e t)) (fun t => t.2)).beam.widen
    ((Lin.refl _).const_mul _).poly ((Lin.refl _).const_mul _).poly (fun _ => l.lower ..)
    (fun _ => l.upper ..)

private lemma full
    {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℂ C] [CostLinear ℂ C]
    {X Y : I → C} {T a b : I → ℝ} {z : I → ℂ} {f : ∀ i, X i ⟶ Y i}
    (h : SubQ T (fun i => boost (a i) (b i) (z i) • f i))
    (hab : a ≤ b)
    (ha : ∀ i, 0.08 * T i ≤ a i)
    (hb : ∀ i, b i ≤ 2 * T i) :
    SubQ T (fun i => Complex.ofReal (exp (-headwind (T i) (z i))) • f i) := by
  let r (i) := Complex.ofReal (exp (-headwind (T i) (z i) + typeShift (a i) (b i) (z i)))
  have hr : ExpLin T (fun i => ‖r i‖) := (ExpLin.const T 1).of_le' fun i => by
    simp only [r,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [exp_le_one_iff, neg_add_nonpos_iff]
    exact max_le (le_typeShift ⟨ha i,(hab i).trans (hb i)⟩ _)
      (le_typeShift ⟨(ha i).trans (hab i),hb i⟩ _)
  refine (h.smul hr).congr fun i => ?_
  unfold r
  rw [smul_smul, boost, ← Complex.ofReal_mul, ← exp_add]
  simp

variable (σ : Strategy B.toContext Y)

include l in
lemma clear (h : Season d n) (y : ∀ i, P4.Entry (d i).S Y)
    (x x' : ∀ i, Center (n i))
    {u v : I → ℝ} {j : Cut u} {j' : Cut v}
    {r : Roll Y d (fun i => p.braid (d i) (n i) (x i)) j}
    {r' : Roll Y d (fun i => p.braid (d i) (n i) (x' i)) j'}
    (hr : σ.Silken r) (hr' : σ.Silken r')
    (hu : Lin (reach d) u) (hv : Lin (reach d) v)
    (hn : Lin (reach d) (fun i => n i))
    {z} (hz : Sky d z) :
    SubQ (reach d) (fun i =>
      Complex.ofReal (exp (-headwind (reach d i) (z i))) •
        (r.spool.t.atI i ≫
         (EntCat.eval (z i)).map (cell ((p (d i) (n i)).vista ⟨Y,y i⟩) (x i) (x' i)) ≫
         r'.spool.s.atI i).mat () ()) := by
  simp only [l.cell_vista, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    MatSystem.mat_sum, Mat.sum_apply, Finset.smul_sum]
  refine Affordable.sum (tags d) ?_
  let e := fun t : Σ i, (d i).Tags => t.1
  have he : Season (d ∘ e) (n ∘ e) := fun i => h (e i)
  have t := l.tone he (fun t => y (e t)) (fun t => x (e t)) (fun t => x' (e t)) (fun t => t.2)
  have w := σ.sharp (σ.reindex hr e) (σ.reindex hr' e) (hu.comp e) (hv.comp e) t (hn.comp e)
    (fun _ => l.lower ..) (fun _ => l.upper ..) (z := z ∘ e) (hz.comp e)
  exact full w t.le (fun _ => l.lower ..) (fun _ => l.upper ..)


lemma budget_jump {T : I → ℝ} {a : Runway} (q : Board T a) (h : 0 ≤ T q.i) :
    a.K (T q.i) ≤ q.j :=
  (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (mul_nonneg (by norm_num) h))).trans
    ((a.gap _).trans (Int.cast_le.mpr q.ge))

variable (d n) (a : Runway)

lemma amt (i) : 0 ≤ annual d n i :=
  add_nonneg (d i).pos.le (abs_nonneg _)

abbrev Dial := Board (reach d) a

abbrev width (q : Dial d a) := annual d n q.i + ell q.j

lemma width_year : Lin (width d n a) (fun q => annual d n q.i) :=
  (Lin.refl _).of_le' fun q => by
    rw [abs_of_nonneg (amt ..)]
    exact le_add_of_nonneg_right (ell_nonneg _)

lemma width_n : Lin (width d n a) (fun q => n q.i) :=
  (width_year ..).of_le' fun q => le_add_of_nonneg_left (d q.i).pos.le

abbrev scale : Profile (Dial d a) :=
  tide (fun q => d q.i) <| (width_year d n a).of_le' fun q => by
    rw [abs_of_pos (d q.i).pos]
    exact le_add_of_nonneg_right (abs_nonneg _)

abbrev depth : Cut (width d n a) :=
  ⟨Board.j, (Lin.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (amt ..)⟩

abbrev carrier (q : Dial d a) := Center (n q.i)

lemma channels :
    ExpLin (width d n a) (fun q => Nat.card (carrier d n a q)) := by
  simp only [carrier, Nat.card_eq_fintype_card, Center.card,
    ← Int.cast_natCast (R := ℝ), Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  exact ((width_n ..).max (.const _ 0)).expLin

variable {d}

abbrev stations (p : FleetPlan B) (y : ∀ i, P4.Entry (d i).S Y) (q : Dial d a) :
    carrier d n a q → EntCat (InkCat B.toContext) :=
  (p (d q.i) (n q.i)).inkStone ⟨Y,y q.i⟩

abbrev music (p : FleetPlan B) (y : ∀ i, P4.Entry (d i).S Y) :
    Program (stations n a p y) :=
  fun q => (p (d q.i) (n q.i)).vista ⟨Y,y q.i⟩

variable {n}
include l

lemma pulses (h : Season d n) (y : ∀ i, P4.Entry (d i).S Y) :
    Pulses (scale d n a) (music n a p y) := by
  let e := fun t : PairIx (carrier d n a) => t.1.i
  have he : Season (d ∘ e) (n ∘ e) := fun i => h (e i)
  exact (l.pulse he (fun t => y (e t)) (fun t => t.2.1) (fun t => t.2.2)).mono
    ((scale d n a).lin.poly.comp Sigma.fst) (Lin.refl _)

include σ

lemma broadcast (h : Season d n) (y : ∀ i, P4.Entry (d i).S Y) :
    ∃ (a : Runway) (s : Stereo InkCat.rank (scale d n a) (stations n a p y) Board.j),
      s.Clear (music n a p y) := by
  let pre := fun t : Σ i, Center (n i) => t.1
  have hp : Season (d ∘ pre) (n ∘ pre) := fun t => h t.1
  obtain ⟨H,ready⟩ := σ.ready (l.bright hp fun t => t.2)
  obtain ⟨a,fee⟩ := Runway.above (fun t => le_trans (by norm_num) (d (pre t)).large) H.bound
  let D := carrier d n a
  let e := fun t : Sigma D => (⟨t.1.i,t.2⟩ : Σ i, Center (n i))
  let c := (depth d n a).reindex (Sigma.fst (β := D))
  obtain ⟨r,hr⟩ := ready e ((width_year d n a).comp Sigma.fst) c (fun t =>
    Int.cast_le (R := ℝ) |>.mp <| (fee (e t)).trans (budget_jump t.1 (d t.1.i).pos.le))
  have pos (q : Dial d a) : 0 < q.j :=
    Int.cast_pos (R := ℝ) |>.mp <| (exp_pos _).trans_le (budget_jump q (d q.i).pos.le)
  refine ⟨a,⟨(fun q => le_trans (by norm_num) (d q.i).large), channels ..,
    r.stock.format,⟨r.spool,c.bound,fun t => pos t.1⟩⟩,?_⟩
  intro K f x x' z hu hz
  let g (k : K) := (f k).i
  have hg : Season (d ∘ g) (n ∘ g) := fun k => h (g k)
  exact l.clear σ hg (fun k => y (g k)) x x'
    (σ.reindex hr fun k => ⟨f k,x k⟩)
    (σ.reindex hr fun k => ⟨f k,x' k⟩)
    hu hu (hu.trans ((width_n d n a).comp f)) hz

end License
end BSD.P5.Transfer

/-!
## Transfer conclusion

Play the recordings. Sharp values through the lens give sharp jets.
Pick the runway after estimating the coarse wavelet price on all cards,
so the same bar is available for every cut beyond the star.
-/

namespace BSD.P5.Transfer

open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Windows
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  [Linear ℂ C] [CostLinear ℂ C]
  {I : Type} {r : C → ℝ≥0∞}

namespace Stereo

variable [Linear ℝ C] [CostLinear ℝ C]
  {J : I → Type} [∀ i, Fintype (J i)] {X : ∀ i, J i → EntCat C}
  {u : Profile I} {j : I → ℤ}
  (s : Stereo r u X j) (W : Program X)

lemma prices (h : Pulses u W) :
    ∃ K, (∀ i, 1 ≤ K i) ∧ ExpLin u.t K ∧
      Prices u.t u K (fun i => 2 * u.t i + 3) (s.enlarged W) :=
  Prices.exists_sum (Prices.of_wavelet (s.enlarged_pulses W h)
    (u.lin.poly.comp Sigma.fst)
    (fun q x => s.nonneg q.1 ⟨q.2.2,x⟩) (fun q => u.nonneg q.1)
    (fun _ => add_le_add le_rfl (by norm_num)))

lemma sell (h : Pulses u W) (c : s.Clear W) :
    ∃ K, ExpLin u.t K ∧ Sale r u.t u K j (s.enlarged W) := by
  obtain ⟨K,one,b,p⟩ := s.prices W h
  refine ⟨K,b,⟨⟨s.large,one,s.nonneg,s.caliber,?_⟩,s.gap,Discount.of_values p s.large ?_⟩⟩
  · exact p.resize (fun i => by linarith [s.large i]) (fun _ => add_le_add le_rfl (by norm_num))
  · intro d
    exact s.values W c (fun q : Special u.t u (Stage s.deck) d => q.val.i.i) (fun q => q.val.i.z)
      (Special.small d) (Special.height d) _ _ (fun q => q.property.1) (fun q => q.property.2.1)

end Stereo

lemma reschedule {T u : I → ℝ} {X : I → EntCat C} {W : ∀ i, X i ⟶ X i} {a : Runway}
    (t : ∀ i, 1 ≤ T i)
    (g : ∀ q : Board T a, Grow (X q.i))
    (pins : ∀ q, PinnedPlus (g q).s ∧ PinnedPlus (g q).r)
    (sale : ∃ K, ExpLin (fun q : Board T a => T q.i) K ∧
      Sale r (fun q => T q.i) (fun q => u q.i + ell q.j) K Board.j
        (fun q => (g q).enlarge (W q.i))) :
    Access r T u W := by
  obtain ⟨K,b,p⟩ := sale
  obtain ⟨f,fee⟩ := Runway.above (fun q : Board T a => t q.i) (b.max (a.cut _))
  have ge (q : Board T f) : a.star (T q.i) ≤ q.j := by
    rw [← Int.cast_le (R := ℝ)]
    exact le_trans (le_max_right ..) ((fee ⟨q.i,_,le_rfl⟩).trans
      (License.budget_jump q (zero_le_one.trans (t q.i))))
  let e (q : Board T f) : Board T a := ⟨q.i,q.j,ge q⟩
  exact ⟨f,fun q => g (e q),(p.reindex e).widen (fun q => le_trans (le_max_left ..) (fee (e q))),
    fun q => pins (e q)⟩

namespace License

variable {B : Basin} {Y : Primary} {p : FleetPlan B}
  (l : License p Y) (σ : Strategy B.toContext Y)

include l σ

lemma access {d : I → Port} {n : I → ℤ} (h : Season d n) (y : ∀ i, P4.Entry (d i).S Y) :
    Access InkCat.rank (fun i => (d i).T) (annual d n)
      (fun i => (p (d i) (n i)).vista ⟨Y,y i⟩) := by
  obtain ⟨a,s,c⟩ := l.broadcast σ h y
  exact reschedule (fun i => le_trans (by norm_num) (d i).large) s.pack
    (fun _ => ⟨Cassette.split_plus _,Cassette.splice_plus _⟩)
    (s.sell _ (l.pulses _ h y) c)

theorem bonus :
    Bonus InkCat.rank
      (fun i : Ports Y × ℤ => i.1.val.T)
      (fun i => |(i.2 : ℝ)|)
      (fun i => (p i.1.val i.2).vista i.1.entry) :=
  ⟨0,l.access σ (I := Early (fun i : Ports Y × ℤ => i.1.val.T) (fun i => |(i.2 : ℝ)|) 0)
    (d := fun q => q.val.1.val) (n := fun q => q.val.2)
    (fun q => q.property.2) (fun q => q.val.1.property)⟩

end License

end BSD.P5.Transfer

end OAI.NumberTheory.BirchSwinnertonDyer
