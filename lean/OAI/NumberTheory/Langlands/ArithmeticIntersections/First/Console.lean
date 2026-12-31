module
import OAI.NumberTheory.Langlands.LField.Basic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.EntryMatrix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Printing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Amp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Debit

/-! # Roller implementation from digital models sector by sector -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped _root_.Topology

/-- Remaining slit counts. -/
class ReadTheory : Prop where
  separates (o : OrdFrame) : Separates o
  loss (o : OrdFrame) {F : GField} {p : Nat.Primes} (ι : F →+* Cp p)
    {f : Profile F.G} (hf : f.Step) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ H in atTop, Tendsto (printSeries ((bar ι f).I H ⊔ (vertical ι t).I H))
      o.U.f (𝓝 (F.d * f.moment * t))

variable [Fire] {B : Base} {o : OrdFrame} {T : PlaceTower}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]

/-- A selection of ordinary models. -/
structure Console (T : PlaceTower) (N : Sky o.kit B.R) where
  rated : Rated N
  model {n : ℕ} {p : Nat.Primes} (v : AbovePrime (T.K n) p) :
    Meters.OrdinaryModel o p (N.loc (B.place _ v.1.toPlace))
  C : GField → ℝ

namespace Console

open ArithmeticGeometry.Langlands

variable (S : Console T N)

abbrev base : Machine o T where
  toEngine := S.rated.engine T
  shift := S.rated.shift T
  flat := S.rated.flat T
  mass := S.rated.mass T
  C := S.C
  slot := fun _ _ _ _ => ⊥

variable {n : ℕ} {p : Nat.Primes} {F : GField}

abbrev disk (v : AbovePrime (T.K n) p) : Disk o p where
  G := N.loc (B.place _ v.1.toPlace)
  hr := S.rated.ratesOK.solar (N.sun _)
  W := S.rated.windows _
  M := S.model v

def Valid (E : Set Nat.Primes) : Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ ⦃n⦄ (v : AbovePrime (T.K n) p), (S.disk v).Valid

abbrev roller : Roller S.base.toEngine where
  image h v m W f := (S.disk v).entry (bar (through T h v) f) m W

lemma ker {U V : Width o} {i : Ix} (hop : Hop U.w V.w i) (F : GField) (m : Axes o)
    (v : AbovePrime (T.K n) p) (a b : ℝ) :
    S.base.sp n v.1 (S.base.index F m U i) a b =
      (((S.disk v).seg a b).map (rad F m U V i)).ker :=
  (S.base.win_kernel hop v.1 a b).symm

variable {S} {v : AbovePrime (T.K n) p}
  (g : (S.disk v).Valid) (h : F ≤ T.K n)

local notation "R" => bar (through T h v)
local notation "D" => S.disk v

include g

omit [B.Regular] in
private lemma play {f : Profile F.G} (hf : f.Step) : (D).Works (R f) :=
  ⟨g,bar_good hf⟩

omit g in
lemma fits {m U f a b} (fit : S.roller.Fits h v m U f) (hab : a ≤ b) :
    (D).Fits (R f) m U a b := by
  rw [Disk.Fits, bar_size]
  exact fit hab

variable [BoxBranchAPI] [ReadTheory]

private lemma outcome {m : Axes o} {U V : Width o} {f : Profile F.G} (hf : f.Step)
    (fit : S.roller.Fits h v m U f) {i : Ix} (hop : Hop U.w V.w i) :
    ∀ᶠ H in atTop,
      let a := rk (S.roller.image h v m U f 0 H ⊓
        S.base.sp n v.1 (S.base.index F m U i) 0 H)
      let c := m.r F * f.moment * i p
      c ≤ a ∧ (S.roller.Fits h v m V f → a = c) := by
  have ht := hop.nn p
  have e := play g h hf
  have z : (D).Works (vertical (through T h v) (i p)) := ⟨g, vertical_good _ ht⟩
  filter_upwards [eventually_ge_atTop 0,
    ReadTheory.loss o (through T h v) hf ht] with H hH hlim
  dsimp only
  have hh := sub_nonneg.mpr hH
  obtain ⟨W,hx,hz,le⟩ := ((e.good.larger hh).and ((z.good.larger hh).and
    (larger_tendsto.eventually (eventually_ge_atTop V.w)))).exists
  have op := factor_fits F m hop.nn (u:=V.w) (v:=U.w) (by linarith [hop.sub_degree])
  let L := Disk.Works.loss (D) (R f) (scaleOp (m:=m) (factor i))
  have hl : L W W 0 H = m.r F * f.moment * i p := by
    change rk (_ ⊓ (((D).seg 0 H).map (rad F m W W i)).ker) = _
    rw [e.rad_meet _ m hH hx i ht hz,
      e.overlap m z hH (c := F.d * f.moment * i p) (by rwa [sub_zero]) hx hz]
    change _ = (m.ρ * F.d) * f.moment * i p
    ring
  rw [S.ker hop,← hl]
  exact ⟨e.loss_ge op hH (fits h fit hH) hx le,
    fun hv => e.loss_exact e op hH (fits h fit hH) hx le hx (fits h hv hH) (e.raw_rad m hH hx i)⟩

lemma law : S.roller.Law S.base.shift h v where
  cross hf hy hab := (play g h hf).cross _ _ (play g h hy) hab
  active {m W} _ hf hact _ _ hab := by
    have hr := (play g h hf).active m (U:=W) hab (by simpa [bar] using hact)
    rw [Disk.Fits,bar_size] at hr
    exact hr
  strict hf fit := by
    rw [← bar_size (through T h v)]
    exact (play g h hf).strict _ _ (fun _ _ hab => fits h fit hab)
  clock hf hab := (play g h hf).move _ _ hab
  away hf hab := (play g h hf).away _ hab
  printValid := printValid _ _
  meet hf hy hab fit := (play g h hf).print _ _ (play g h hy) hab
    (play g h (hf.sup hy)) (fits h fit hab)
  increment {m W f} C {t _ _} hf ht hw hab hd := by
    let V := o.width (W.w-t)
    have hV : V.w = W.w-t := width_w (by linarith)
    have htn := C.charge_nonneg.trans ht
    have hop : Hop W.w V.w (Finsupp.single p t) :=
      ⟨Finsupp.single_nonneg.mpr htn,V.nonneg,by rw [hV,Finsupp.degree_single]⟩
    rw [S.ker hop]
    exact (play g h hf).cutoff m C htn (by simpa [bar] using ht)
      (by linarith) hab (by simpa [bar] using hd)
  loss_ge {_ U _ i} hf fit hi hw := by
    let V := o.width (U.w-i.degree)
    have hop : Hop U.w V.w i := ⟨hi,V.nonneg,(width_w (by linarith)).symm⟩
    exact (outcome g h hf fit hop).mono fun _ hh => hh.1
  loss_eq hf fit fit' hop := (outcome g h hf fit hop).mono fun _ hh => hh.2 fit'
  row hb hf hy := (play g h hf).steers (play g h hy) hb
  mono hb hf hab fit fit' := (play g h hf).plentiful hb hab (fits h fit hab) (fits h fit' hab)

omit g

lemma Valid.works {E : Set Nat.Primes} (h : S.Valid E) : S.roller.Works S.base.shift E :=
  fun _ hp _ _ i v => law (h hp v) i

omit [ReadTheory] in
lemma Valid.amp (h : S.Valid Set.univ) : S.roller.Amplifies := by
  intro F K j
  obtain ⟨n,i,⟨v⟩⟩ := sector_exists T K ⟨2,Nat.prime_two⟩
  have g := h trivial v
  have ext : (through T i v).comp (GField.incl j) = through T (j.trans i) v := by
    ext x
    simp only [through,RingHom.comp_apply,GField.incl,LField.incl_incl]
  exact ⟨_,_,i,v, fun a m U _ _ _ hf hab =>
    (play g (j.trans i) hf).reeling j ext (play g i (Machine.Album.step_refine hf)) m a U hab⟩

end Console
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
