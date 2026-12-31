module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice

/-!
# Carrier, amplitude and synthesis

Towards the high angular gap inverse (`ADS jbelt`). Inversion on
a single joint radial-angular Fourier mode, then synthesis via
the joint Fourier expansion to obtain the localized solution operator
`Duct.motor`. Mixed-width pitch coordinates;
full gauge-fixed Einstein operator `P` on actual fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

/-- Full carrier parameters: label, radial frequency, extra angular frequency. -/
abbrev Tone := Label × (K × K)

variable {s : Stage} {d : Dial s}

namespace Tone

abbrev lab (v : Tone) := v.1
abbrev r (v : Tone) := v.2.1
abbrev k (v : Tone) := v.2.2
abbrev b (v : Tone) := v.lab.b
abbrev q (v : Tone) := v.lab.q
abbrev m (v : Tone) := v.lab.ell + v.k

end Tone

/-- Live mode. -/
structure Hot (d : Dial s) (v : Tone) : Prop where
  cheap : Cheap s v.lab
  int : IntK v.k
  tall : ¬Price (-d.w) v.k
  width : Price (-s.bandN) v.k
  rad : Price (-d.R) v.r

structure Size (d : Dial s) (v : Tone) (z : ℝ) : Prop extends Hot d v where
  exact : ExactPrice (-z) v.2

variable {v : Tone} {z : ℝ}

lemma Hot.size (h : Hot d v) : ∃ z, Size d v z := by
  have hn : v.2 ≠ 0 := fun hn =>
    h.tall (show Price _ v.2.2 by rw [hn]; exact Price.zero)
  obtain ⟨z,hz⟩ := exists_exact hn
  exact ⟨-z,h,by simpa⟩

lemma Hot.ang (h : Hot d v) : Price (-s.bandN) v.m :=
  (h.cheap.snd.mono (neg_le_neg (d.base.trans d.cap))).add h.width

namespace Size

lemma rad_price (h : Size d v z) : Price (-z) v.r := h.exact.price.fst
lemma ang (h : Size d v z) : Price (-z) v.k := h.exact.price.snd

lemma gt (h : Size d v z) : d.w < z :=
  lt_of_not_ge fun e => h.tall (h.ang.mono (neg_le_neg e))

lemma floor (h : Size d v z) : ankle s < z := d.base.trans_lt h.gt
lemma pos (h : Size d v z) : 0 < z := d.pos.trans h.gt

lemma base (h : Size d v z) : High (-z) v.lab :=
  h.cheap.high (neg_lt_neg h.floor)

lemma b (h : Size d v z) : High (-z) v.b := h.base.fst.fst
lemma q (h : Size d v z) : High (-z) v.q := h.base.fst.snd
lemma m (h : Size d v z) : Price (-z) v.m := h.base.snd.price.add h.ang

lemma le (h : Size d v z) : z ≤ d.R :=
  neg_le_neg_iff.mp (h.exact.price_iff.mp ⟨h.rad,h.width.mono (neg_le_neg d.row)⟩)

end Size

/-! ## Saturated phase -/

def squash (s : Stage) (x : K) := radialCutZ (ankle s) x * x

def reed (s : Stage) (x : K) := (s.ξ x)⁻¹

abbrev tin (s : Stage) (X : K4) := squash s (X 2) * reed s (X 3)

def carrier (s : Stage) (v : Tone) (X : K4) :=
  v.b * X 0 + v.q * X 1 + (v.r * tin s X + v.m * X 3)

abbrev wave (s : Stage) (v : Tone) := crest (carrier s v) 1

abbrev nudge (s : Stage) (X : K4) := squash s (X 2) * difZ (reed s) (X 3) 1

/-- Proxy phase gradient. Agrees on play area; the denominator
computed using this version never degenerates anywhere. -/
def spike (s : Stage) (v : Tone) (X : K4) : K4 :=
  ![v.b, v.q, v.r * reed s (X 3), v.r * nudge s X + v.m]

def drum (s : Stage) (G : Rest) (v : Tone) (X : K4) : KC :=
  norm2 G X (fun i => spike s v X i)

lemma price_squash (s) : Price (ankle s) (squash s) := by
  intro x
  unfold squash
  by_cases e : radialCutZ (ankle s) x = 0
  · rw [e,zero_mul]; exact .zero
  simpa using (price_radialCutZ (ankle s) x).mul (radialCutZ_support e)

lemma squash_eq {X} (hx : X ∈ bank (foot s)) : squash s (X 2) = X 2 := by
  rw [squash,radialCutZ_one (Price.high hx (ankle_foot s)),one_mul]

lemma tin_eq {X} (hx : X ∈ bank (foot s)) : tin s X = lane s X := by
  rw [tin,squash_eq hx,lane,div_eq_mul_inv]; rfl

lemma periodic_reed (d : Dial s) : Periodic (reed s) :=
  fun _ _ hk => congrArg Inv.inv (d.grid.periodic _ _ hk)

lemma periodic_reed' (d : Dial s) : Periodic (fun u => difZ (reed s) u 1) := by
  intro u k hk
  exact difZ_congr_line (.of_forall fun t => by rw [add_right_comm,periodic_reed d _ _ hk])

lemma still_tin (d : Dial s) : Still (tin s) := by
  intro X y u k hk
  change squash s (X 2+0) * reed s (X 3+2*K.pi*k) = _
  rw [periodic_reed d _ _ hk,add_zero]

lemma still_nudge (d : Dial s) : Still (nudge s) := by
  intro X y u k hk
  change squash s (X 2+0) * difZ (reed s) (X 3+2*K.pi*k) 1 = _
  rw [add_zero]
  exact congrArg (squash s (X 2) * ·) (periodic_reed' d _ _ hk)

lemma still_spike (d : Dial s) (v) : Still (spike s v) := by
  intro X y u k hk
  unfold spike
  rw [still_nudge d _ _ _ _ hk,
    show reed s ((X + shift4 y u k) 3) = reed s (X 3) from periodic_reed d _ _ hk]

lemma reed_exact (d : Dial s) (x) : ExactPrice 0 (reed s x) := by
  simpa [reed] using (d.grid.exact x).inv

lemma price_tin (d : Dial s) : Price (ankle s) (tin s) :=
  fun X => ((price_squash s _).mul (reed_exact d _).price).mono (by simp)

lemma carrier_shift (d : Dial s) (v X y u k) (hk : IntK k) :
    carrier s v (X + shift4 y u k) =
      v.b*y + v.q*u + 2*K.pi*(v.m*k) + carrier s v X := by
  unfold carrier
  rw [still_tin d _ _ _ _ hk]
  simp only [shift4, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma flo_wave (h : Hot d v) : Flo v.lab (wave s v) := by
  intro X y u k hk
  rw [wave,crest,carrier_shift d _ _ _ _ _ hk,one_mul,KC.phase_add,Tone.m,add_mul,mul_add,
    ← add_assoc,KC.phase_add]
  rw [show KC.phase (2*K.pi*(v.k*k)) = 1 from (h.int.mul hk).wave_eq_one,mul_one]
  simp only [crest, one_mul]; rfl

omit [Request] [Design] [Forecast] in
lemma uniform_coord {w} {f : K → K} (hf : UniformZ w f) (i : Fin 4) :
    UniformZ w (fun X : K4 => f (X i)) :=
  hf.comp (UniformZ.id.apply i) fun _ _ e => High.apply e i

section
variable [ArcTheory]

lemma uniform_reed (d : Dial s) : UniformZ (geo s) (reed s) :=
  d.grid.uniform.inv d.grid.exact

lemma nudge_high (d : Dial s) (X) : High 0 (nudge s X) :=
  ((price_squash s _).mul
    ((uniform_reed d).price_difZ (fun x => (reed_exact d x).price) .one _)).high
    (by linarith [ankle_geo s])

variable [ElemTheory]

lemma uniform_squash (s) : UniformZ (ankle s) (squash s) :=
  UniformZ.mul' ⟨lifts_radialCutZ _, hol_radialCutZ _⟩ .id

lemma uniform_tin (d : Dial s) : UniformZ (ankle s) (tin s) :=
  (uniform_coord (uniform_squash s) _).mul'
    ((uniform_coord (uniform_reed d) _).mono' (ankle_geo s).le)

lemma uniform_carrier (d : Dial s) (v) : UniformZ (ankle s) (carrier s v) :=
  .add' (.add' (.mul' (.const _) (UniformZ.id.apply _))
    (.mul' (.const _) (UniformZ.id.apply _)))
    (.add' (.mul' (.const _) (uniform_tin d)) (.mul' (.const _) (UniformZ.id.apply _)))

lemma Size.crest (h : Size d v z) {u} (hu : ankle s ≤ u) {t : K} (ht : Price (z-u) t) :
    UniformZ u (crest (carrier s v) t) := by
  refine UniformZ.phase.comp (.mul' (.const _) ((uniform_carrier d _).mono' hu)) ?_
  intro X Y he
  change High u (Y-X) at he
  change High 0 (t * carrier s v Y - t * carrier s v X)
  rw [← mul_sub]
  have hm : High u (tin s Y - tin s X) := by
    simpa using (uniform_tin d).high_sub (price_tin d) he
  have hc : High (-z+u) (carrier s v Y - carrier s v X) := by
    unfold carrier
    rw [add_sub_add_comm, add_sub_add_comm (v.b * _), add_sub_add_comm (v.r * _),
      ← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub]
    exact ((h.b.price.mul_high (he.apply _)).add (h.q.price.mul_high (he.apply _))).add
      ((h.rad_price.mul_high hm).add (h.m.mul_high (he.apply _)))
  exact (ht.mul_high hc).mono (by linarith)

lemma Hot.uni_wave (h : Hot d v) : UniformZ d.R (wave s v) :=
  let ⟨_, hz⟩ := h.size
  hz.crest (d.base.trans d.rad) (Price.one.mono (sub_nonpos.mpr hz.le))

variable [TransferTheory] [FilterTheory]

lemma uniform_nudge (d : Dial s) : UniformZ (ankle s) (nudge s) :=
  (uniform_coord (uniform_squash s) _).mul'
    ((uniform_coord ((uniform_reed d).difZ_dir _) _).mono' (ankle_geo s).le)

lemma uniform_spike (d : Dial s) (v) : UniformZ (ankle s) (spike s v) := by
  apply UniformZ.pi
  intro i
  unfold spike
  fin_cases i
  · exact .const v.b
  · exact .const v.q
  · exact (UniformZ.const v.r).mul'
      ((uniform_coord (uniform_reed d) 3).mono' (ankle_geo s).le)
  · exact ((UniformZ.const v.r).mul' (uniform_nudge d)).add' (.const v.m)

end

section
variable [ArcTheory] [ElemTheory] {X : K4}

lemma D_carrier (d : Dial s) (v) (hx : X ∈ bank (foot s)) (i) :
    Cal.D i (carrier s v) X = spike s v X i := by
  let H (a : K) := HolAt.const (x:=X) a
  let e (i) : HolAt (fun Y : K4 => Y i) X := HolAt.id.apply i
  let v0 := (H v.b).mul (e 0)
  let v1 := (H v.q).mul (e 1)
  let v3 := (H v.m).mul (e 3)
  let yt := (uniform_tin d).holAt X
  let v2 := (H v.r).mul yt
  let clip := (uniform_coord (uniform_squash s) 2).holAt X
  let sig := (uniform_coord (uniform_reed d) 3).holAt X
  have hd (V : K4) : difZ (tin s) X V =
      V 2 * reed s (X 3) + squash s (X 2) * difZ (reed s) (X 3) (V 3) := by
    unfold tin
    rw [clip.difZ_mul sig, ((uniform_reed d).holAt _).difZ_comp (e 3),
      difZ_congr (g:=fun Y => Y 2) (by
        filter_upwards [mem_nhdsZ.mpr (bank_wide.near hx)] with Y hy using squash_eq hy),
      HolAt.id.difZ_apply, HolAt.id.difZ_apply, difZ_id]
  change difZ (carrier s v) X (Pi.single i 1) = _
  unfold carrier
  rw [(v0.add v1).difZ_add (v2.add v3), v0.difZ_add v1, v2.difZ_add v3,
    (H _).difZ_mul (e 0), (H _).difZ_mul (e 1),
    (H _).difZ_mul yt, (H _).difZ_mul (e 3), hd]
  rw [HolAt.id.difZ_apply, HolAt.id.difZ_apply, HolAt.id.difZ_apply, difZ_id]
  simp only [difZ_const, zero_mul, zero_add]
  fin_cases i <;> simp [spike, nudge]
end

/-! ## Ellipticity -/

variable {G : Rest}

lemma row_gc (h : Calm s G) (X i) : G.gc X 2 i = if i = 2 then 1 else 0 := by
  simp [Rest.gc,h.timber.gaussian X]

lemma ofK_inv (h : Calm s G) (X i j) :
    (G.gc X)⁻¹ i j = ((G.g X)⁻¹ i j : K) := by
  let f := algebraMap K KC
  have m : IsUnit (G.g X).det := (h.timber.valid.det X).ne_zero.isUnit
  have e : (G.gc X)⁻¹ = ((G.g X)⁻¹).map f := by
    apply Matrix.inv_eq_right_inv
    rw [Rest.gc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ m,
      Matrix.map_one _ (map_zero f) (map_one f)]
  rw [e]; rfl

section
variable [ProfileTheory]

lemma col_gc (h : Calm s G) (X i) : G.gc X i 2 = if i = 2 then 1 else 0 :=
  ((metric h X).isSymm.apply ..).trans (row_gc h X i)

lemma row_inv (h : Calm s G) (X i) : (G.gc X)⁻¹ 2 i = if i = 2 then 1 else 0 := by
  have e := Matrix.ext_iff.mpr (Matrix.mul_nonsing_inv _ (Quiet.unit h X)) 2 i
  simpa [Matrix.mul_apply,row_gc h,Matrix.one_apply,eq_comm (a:=2) (b:=i)] using e

lemma col_inv (h : Calm s G) (X i) : (G.gc X)⁻¹ i 2 = if i = 2 then 1 else 0 :=
  ((metric h X).isSymm.inv.apply ..).trans (row_inv h X i)
end

omit [Request] [Design] [Forecast] in
lemma ellipse {r k a c : K} {z} (he : ExactPrice (-z) (r,k))
    (ha : ExactPrice 0 a) (hc : ExactPrice 0 c) (hp : 0 < c) :
    ExactPrice (-(z+z)) ((r*a)^2 + c*k^2) := by
  have ex : 0 ≤ (r*a)^2 := sq_nonneg _
  have ey : 0 ≤ c*k^2 := by positivity
  refine ⟨?_,?_⟩
  · rw [sq,sq]
    have x : Price (-z) (r*a) := by simpa using he.price.fst.mul ha.price
    have y := he.price.snd
    rw [neg_add]
    exact (x.mul x).add ((hc.price.mul (y.mul y)).mono (by linarith))
  · have eh : Low (-z) r ∨ Low (-z) k := not_and_or.mp (mt (high_prod_iff (x:=(r,k))).mpr he.low)
    rw [neg_add]
    rcases eh with h|h
    · have x : Low (-z) (r*a) := by simpa using h.mul ha.low
      have lx : Low (-z+-z) ((r*a)^2) := by rw [sq]; exact x.mul x
      exact lx.of_abs_le (by rw [abs_of_nonneg ex, abs_of_nonneg (add_nonneg ex ey)]; linarith)
    · have ly : Low (-z+-z) (c*k^2) := by rw [sq]; simpa using hc.low.mul (h.mul h)
      exact ly.of_abs_le (by rw [abs_of_nonneg ey, abs_of_nonneg (add_nonneg ex ey)]; linarith)

abbrev stick (s : Stage) (v : Tone) (X : K4) : Vec :=
  ![0, 0, ((v.r * reed s (X 3) : K) : KC), v.k]
abbrev pick (s : Stage) (v : Tone) (X : K4) : Vec := fun i => spike s v X i

namespace Size

lemma price_stick (h : Size d v z) (X) : Price (-z) (stick s v X) := by
  intro i
  fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact ((h.rad_price.mul (reed_exact d (X 3)).price).mono (by simp)).ofK
  · exact h.ang.ofK

lemma stick_exact [ProfileTheory] (h : Size d v z) (hg : Calm s G) (X) :
    ExactPrice (-(z+z)) (norm2 G X (stick s v X)) := by
  have e := ellipse (r:=v.r) (k:=v.k) h.exact (reed_exact d (X 3))
    (hg.trans.unit X) (hg.trans.pos X)
  refine Eq.mpr (congrArg (ExactPrice _) ?_) e.ofK
  simp [norm2,Matrix.mulVec,dotProduct,Fin.sum_univ_four,stick,row_inv hg,col_inv hg]
  rw [ofK_inv hg]
  ring

variable [ArcTheory]

lemma high_sub (h : Size d v z) (X) :
    High (-z) (pick s v X - stick s v X) := by
  rw [high_pi_iff]
  intro i
  fin_cases i <;> simp [pick, spike, stick]
  · exact h.b
  · exact h.q
  · rw [← add_assoc, add_sub_cancel_right, ← KC.ofK_mul, ← KC.ofK_mul]
    exact ((h.rad_price.mul_high (nudge_high d X)).ofK.mono (by simp)).add h.base.snd.ofK

lemma drum_exact [ProfileTheory] (h : Size d v z) (hg : Calm s G) (X) :
    ExactPrice (-(z+z)) (drum s G v X) := by
  let x := stick s v X
  let y := pick s v X
  let g := (G.gc X)⁻¹
  have hx := h.price_stick X
  have hs : High (-z) (y-x) := h.high_sub X
  have hp := Quiet.price_inv hg X
  have hy : Price (-z) y := by simpa only [sub_add_cancel,x] using hs.price.add hx
  have hx' : Price (-z) (g *ᵥ x) := by simpa using hp.mulVec hx
  have hs' : High (-z) (g *ᵥ (y-x)) := by
    obtain ⟨_,hh,hk⟩ := hs
    exact (hp.mulVec hk).high (by simpa)
  have hd : High (-(z+z)) (y ⬝ᵥ g *ᵥ y - x ⬝ᵥ g *ᵥ x) := by
    rw [← sub_add_sub_cancel (y ⬝ᵥ g *ᵥ y) (y ⬝ᵥ g *ᵥ x),
      ← dotProduct_sub, ← sub_dotProduct, ← Matrix.mulVec_sub, neg_add]
    exact High.add
      (.sum fun i _ => (hy i).mul_high (hs'.apply _))
      (.sum fun i _ => (hs.apply i).mul_price (hx' i))
  change ExactPrice _ (y ⬝ᵥ g *ᵥ y)
  simpa [x,norm2,g] using (h.stick_exact hg X).add hd

end Size

/-! ## Residual map

`shell` inverts the leading symbol (using `drum` instead of the
literal symbol where we are off support). At a live mode, to
right-invert `castP` on `g` iterate `f ↦ g + residue f`.
-/

abbrev coneP (s : Stage) (G : Rest) (v : Tone) := castP G (carrier s v) 1
abbrev pad (s : Stage) (G : Rest) (v : Tone) : Scalar :=
  fun X => (drum s G v X)⁻¹

def shell (s : Stage) (G : Rest) (v : Tone) (f : MF) :=
  tinting (pad s G v) (undress G f)

def residue (s : Stage) (G : Rest) (v : Tone) (f : MF) :=
  f - coneP s G v (shell s G v f)

/-- Slow amplitude space. -/
structure Hum (a : Hatch d) (f : MF) : Prop where
  sym : SymF f
  still : Still f
  off : Set.EqOn f 0 a.zoneᶜ
  uniform : UniformZ a.e f

variable {a : Hatch d} {f g : MF} {p : ℝ}

namespace Hum

lemma reg (hf : Hum a f) : Reg f := ⟨_,hf.uniform⟩
lemma wide (hf : Hum a f) : UniformZ d.R f :=
  hf.uniform.mono' (a.top.le.trans d.rad)

lemma house (hf : Hum a f) : House (foot s) f :=
  fun _ hx => hf.off (fun hy => hx (a.inside hy))

lemma exists_price [IntegrationTheory] [GenericTheory] (hf : Hum a f) : ∃ p, Price p f :=
  hf.still.flo.exists_price hf.reg.lifts hf.house.short

lemma zero : Hum a 0 := ⟨.zero,fun _ _ _ _ _ => rfl,fun _ _ => rfl,.const 0⟩

lemma add (hf : Hum a f) (hg : Hum a g) : Hum a (f+g) :=
  ⟨hf.sym.add hg.sym, hf.still.add hg.still,
    fun _ hx => by simp [hf.off hx,hg.off hx], hf.uniform.add' hg.uniform⟩

lemma sub (hf : Hum a f) (hg : Hum a g) : Hum a (f-g) :=
  ⟨hf.sym.sub hg.sym, hf.still.sub hg.still,
    fun _ hx => by simp [hf.off hx,hg.off hx], hf.uniform.sub' hg.uniform⟩

lemma complete (a : Hatch d) : CompleteZ {f | Hum a f} := by
  apply CompleteZ.of_closed
  intro f g hf hc
  change ∀ n, Hum a (f n) at hf
  refine ⟨?_,?_,?_,UniformZ.of_convs (fun n => (hf n).uniform) hc⟩
  · intro X
    ext i j : 1
    apply eq_of_price
    intro p
    obtain ⟨n,hn⟩ := (hc p).exists
    have h1 : Price p (f n X j i - g X j i) := hn X j i
    rw [((hf n).sym X).apply] at h1
    exact h1.sub_symm.sub_trans (hn X i j)
  · intro X y u k hk
    apply eq_of_price
    intro p
    obtain ⟨n,hn⟩ := (hc p).exists
    let Y := X + shift4 y u k
    have h1 : Price p (f n X - g Y) := by
      rw [← (hf n).still X y u k hk]
      exact hn Y
    exact h1.sub_symm.sub_trans (hn X)
  · intro X hx
    apply eq_of_price
    intro p
    obtain ⟨n,hn⟩ := (hc p).exists
    rw [← (hf n).off hx]
    exact hn.sub_symm X

end Hum

lemma Hatch.base (a : Hatch d) : ankle s ≤ a.e := (ankle_foot s).le.trans a.floor

lemma still_pad (d : Dial s) (h : Calm s G) (v) : Still (pad s G v) := by
  intro X y u k hk
  have e : G.gc (X + shift4 y u k) = G.gc X := by
    rw [Rest.gc,Rest.gc,h.timber.valid.still _ _ _ _ hk]
  unfold pad drum norm2
  rw [still_spike d v X y u k hk, e]

section
omit [Request] [Design] [Forecast]

lemma price_tinting {m : Scalar} {q} (hm : Price q m) (hf : Price p f) :
    Price (q+p) (tinting m f) :=
  fun _ => (hm _).smul (hf _)

lemma off_tinting (m : Scalar) {U} (hf : Set.EqOn f 0 U) :
    Set.EqOn (tinting m f) 0 U :=
  fun _ hx => by simp [tinting,hf hx]

lemma tinting_sub (m : Scalar) (f g) :
    tinting m (f-g) = tinting m f - tinting m g :=
  funext fun _ => smul_sub ..

lemma price_crest {f : MF} (φ t) (hf : Price p f) :
    Price p (tinting (crest φ t) f) :=
  (price_tinting (q:=0) (fun _ => Price.phase _) hf).mono (by simp)

end

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]

lemma uniform_drum (d : Dial s) (h : Calm s G) (v) :
    UniformZ (ankle s) (drum s G v) :=
  let hp : UniformZ (ankle s) (pick s v) :=
    .pi (fun i => ((uniform_spike d v).apply i).ofK)
  let hi : UniformZ (ankle s) (fun X => (G.gc X)⁻¹) :=
    .matrix fun i j => ((Quiet.inv i j).uniform h).mono' (ankle_geo s).le
  hp.dotProduct (hi.mulVec hp)

lemma uniform_pad (hv : Hot d v) (h : Calm s G) :
    UniformZ (ankle s) (pad s G v) :=
  let ⟨_,hz⟩ := hv.size
  (uniform_drum d h v).inv (hz.drum_exact h)

lemma Hum.shell (hf : Hum a f) (hv : Hot d v) (h : Calm s G) :
    Hum a (shell s G v f) where
  sym := (sym_undress h hf.sym).smul _
  still := (still_pad d h v).smul (dais_undress.flo h hf.reg hf.still.flo).still
  off := off_tinting _ (dais_undress.vanish h a.wide.compl hf.off)
  uniform := ((uniform_pad hv h).mono' a.base).smul
    (dais_undress.uniform h a.slow hf.uniform)

omit [ElemTheory] in
lemma price_shell (hv : Size d v z) (h : Calm s G) (hf : Hum a f) (hp : Price p f) :
    Price (p+2*z) (shell s G v f) :=
  (price_tinting (fun X => (hv.drum_exact h X).low.inv)
    (dais_undress.price h a.slow hf.uniform hp)).mono (by simp; linarith)

omit [ElemTheory] [TransferTheory] [FilterTheory] in
lemma drum_shell (hv : Hot d v) (h : Calm s G) (X) :
    drum s G v X • S G (shell s G v f) X = f X := by
  obtain ⟨_,hz⟩ := hv.size
  have es := congrFun (S_undress h f) X
  rw [S,shell,tinting,density_smul,pad,smul_inv_smul₀ (hz.drum_exact h X).ne_zero]
  exact es

omit [TransferTheory] [FilterTheory] [ProfileTheory] in
lemma Hum.play (hf : Hum a f) (hv : Hot d v) :
    UniformZ d.R (tinting (wave s v) f) :=
  hv.uni_wave.smul hf.wide

lemma still_coneP (hv : Hot d v) (h : Calm s G) (hf : Hum a f) :
    Still (coneP s G v f) := by
  have fl : Flo v.lab (tinting (wave s v) f) := by
    simpa using (flo_wave hv).smul hf.still.flo
  have hc := dais_P.flo h ⟨_,hf.play hv⟩ fl
  rw [wave,castP_eq] at hc
  intro X y u k hk
  apply smul_right_injective _ (show wave s v (X + shift4 y u k) ≠ 0 from KC.phase_ne_zero _)
  refine (hc X y u k hk).trans ?_
  rw [tinting,flo_wave hv X y u k hk,← smul_assoc]

omit [ElemTheory] in
lemma off_castP (h : Calm s G) (φ t) (hf : Hum a f) :
    Set.EqOn (castP G φ t f) 0 a.zoneᶜ :=
  off_tinting _ (dais_P.vanish h a.wide.compl (off_tinting _ hf.off))

lemma norm2_shell (hv : Hot d v) (h : Calm s G) (hf : Hum a f) (X) :
    norm2 G X (grad (carrier s v) X) • S G (shell s G v f) X = f X := by
  by_cases hx : X ∈ a.zone
  · rw [show grad (carrier s v) X = pick s v X from funext fun _ =>
      congrArg KC.ofK (D_carrier d v (a.inside hx) _)]
    exact drum_shell hv h X
  rw [hf.off hx, dais_S.vanish h a.wide.compl (hf.shell hv h).off hx,
    Pi.zero_apply, smul_zero]

lemma residue_eq (hv : Size d v z) (h : Calm s G) (hf : Hum a f)
    {t : K} (ht : ExactPrice (z-a.e) t) :
    residue s G v f =
      (t : KC) • f - P G (shell s G v f) -
      (t : KC)⁻¹ • (castP G (carrier s v) t (shell s G v f) - P G (shell s G v f)) := by
  have hs := hf.shell hv.toHot h
  funext X
  have key := interpolate ⟨_, uniform_carrier d v⟩ ht.ne_zero
    ⟨_,hv.toHot.uni_wave⟩ ⟨_,hv.crest a.base ht.price⟩ h hs.reg hs.sym X
  rw [norm2_shell hv.toHot h hf, sub_smul, one_smul] at key
  unfold residue coneP
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp key)]
  abel

lemma Hum.residue (hf : Hum a f) (hv : Hot d v) (h : Calm s G) :
    Hum a (residue s G v f) := by
  have hs := hf.shell hv h
  refine ⟨hf.sym.sub ((sym_P h ⟨_,hs.play hv⟩ (hs.sym.smul _)).smul _),
    hf.still.sub (still_coneP hv h hs), ?_, ?_⟩
  · intro X hx
    rw [Duct.residue,coneP,Pi.sub_apply,hf.off hx,off_castP h _ _ hs hx,sub_self,Pi.zero_apply]
  obtain ⟨z,hz⟩ := hv.size
  have ht := ExactPrice.mon (z-a.e)
  rw [residue_eq hz h hf ht]
  have hp := dais_P.uniform h a.slow hs.uniform
  exact (((UniformZ.const (KC.ofK (mon (z-a.e)))).smul hf.uniform).sub' hp).sub'
    ((UniformZ.const (KC.ofK (mon (z-a.e)))⁻¹).smul (((hz.crest a.base ht.price.neg).smul
      (dais_P.uniform h a.slow ((hz.crest a.base ht.price).smul hs.uniform))).sub' hp))

lemma price_residue (hv : Hot d v) (h : Calm s G) (hf : Hum a f) (hp : Price p f) :
    Price (p+(d.w - a.e)) (residue s G v f) := by
  obtain ⟨z,hz⟩ := hv.size
  have hs := hf.shell hv h
  have hx := price_shell hz h hf hp
  have hy := dais_P.price h a.slow hs.uniform hx
  have ht := ExactPrice.mon (z-a.e)
  rw [residue_eq hz h hf ht]
  refine ((ht.price.ofK.smul hp).mono (by linarith [hz.gt])).sub
    (hy.mono (by push_cast; linarith [hz.gt,a.top])) |>.sub ?_
  exact (ht.ofK.low.inv.smul ((price_crest _ _
    (dais_P.price h a.slow ((hz.crest a.base ht.price).smul hs.uniform)
      (price_crest _ _ hx))).sub hy)).mono (by push_cast; linarith [hz.gt])

lemma residue_sub (hv : Hot d v) (h : Calm s G) (hf : Hum a f) (hg : Hum a g) :
    residue s G v (f-g) = residue s G v f - residue s G v g := by
  have e : shell s G v (f-g) = shell s G v f - shell s G v g := by
    rw [shell,dais_undress.sub h hf.reg hg.reg,tinting_sub]; rfl
  unfold residue coneP castP
  rw [e,tinting_sub,dais_P.sub h
    ⟨_,(hf.shell hv h).play hv⟩ ⟨_,(hg.shell hv h).play hv⟩,
    tinting_sub, sub_sub_sub_comm]

lemma residue_zero (hv : Hot d v) (h : Calm s G) (a : Hatch d) :
    residue s G v 0 = 0 := by
  simpa using residue_sub hv h (Hum.zero (a:=a)) Hum.zero

end

def spin (s : Stage) (G : Rest) (v : Tone) (g f : MF) := g + residue s G v f

def gather (a : Hatch d) (G : Rest) (v : Tone) (g : MF) :=
  fixedZ (spin s G v g) {f | Hum a f}

def foil (a : Hatch d) (C : Mat) : MF := fun X => a.pane X • C

open Classical in
def amp (a : Hatch d) (G : Rest) (v : Tone) (C : Mat) :=
  if Hot d v then shell s G v (gather a G v (foil a C)) else 0

variable {C : Mat}

lemma hum_foil [ArcTheory] [ElemTheory] (a : Hatch d) (hc : C.IsSymm) : Hum a (foil a C) where
  sym _ := hc.smul _
  still := a.still.post (· • C)
  off _ hx := by simp [foil,a.zero hx]
  uniform := a.uniform.smul (.const C)

lemma price_foil (a : Hatch d) (hp : Price p C) : Price p (foil a C) :=
  fun _ => ((a.price _).smul hp).mono (by simp)

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]

lemma Hum.spin (hf : Hum a f) (hg : Hum a g) (hv : Hot d v) (h : Calm s G) :
    Hum a (spin s G v g f) :=
  hg.add (hf.residue hv h)

lemma spin_zero (a : Hatch d) (hv : Hot d v) (h : Calm s G) (g) :
    spin s G v g 0 = g := by rw [spin,residue_zero hv h a,add_zero]

lemma lip_spin (a : Hatch d) (hv : Hot d v) (h : Calm s G) (g) :
    PriceLip (d.w - a.e) (spin s G v g) {f | Hum a f} := by
  intro f hf k hk p hp
  rw [spin,spin,add_sub_add_left_eq_sub, ← residue_sub hv h hf hk]
  exact price_residue hv h (Hum.sub hf hk) hp

variable [IntegrationTheory] [GenericTheory]

lemma basin_spin (hv : Hot d v) (h : Calm s G) (hg : Hum a g) :
    BasinZ (spin s G v g) {f | Hum a f} where
  nonempty := ⟨0,Hum.zero⟩
  complete := Hum.complete a
  finite _ hf _ hk := (Hum.sub hf hk).exists_price
  mapsTo _ hf := Hum.spin hf hg hv h
  contraction := ⟨_, sub_pos.mpr a.top, lip_spin a hv h g⟩

lemma hum_gather (hv : Hot d v) (h : Calm s G) (hg : Hum a g) :
    Hum a (gather a G v g) :=
  (basin_spin hv h hg).mem

lemma price_gather (hv : Hot d v) (h : Calm s G) (hg : Hum a g) (hp : Price p g) :
    Price p (gather a G v g) := by
  have h₁ := (basin_spin hv h hg).price_fixed_iff (p:=p) Hum.zero
  rw [spin_zero a hv h,sub_zero,sub_zero] at h₁
  exact h₁.mpr hp

lemma solve_gather (hv : Hot d v) (h : Calm s G) (hg : Hum a g) :
    coneP s G v (shell s G v (gather a G v g)) = g := by
  have k : spin s G v g (gather a G v g) = gather a G v g := (basin_spin hv h hg).fixed
  rw [spin,residue,add_sub_left_comm,add_eq_left,sub_eq_zero] at k
  exact k.symm

lemma hum_amp (a : Hatch d) (h : Calm s G) (v) (hc : C.IsSymm) :
    Hum a (amp a G v C) := by
  rw [amp]
  split
  · next hv => exact (hum_gather hv h (hum_foil a hc)).shell hv h
  · exact .zero

lemma price_amp (a : Hatch d) (h : Calm s G) (v) (hc : C.IsSymm) (hp : Price p C) :
    Price p (amp a G v C) := by
  rw [amp]
  split
  · rename_i hv
    obtain ⟨_,hz⟩ := hv.size
    have hg := hum_foil a hc
    exact (price_shell hz h (hum_gather hv h hg)
      (price_gather hv h hg (price_foil a hp))).mono (by linarith [hz.pos])
  · exact .zero

lemma solve_amp (a : Hatch d) (h : Calm s G) (hv : Hot d v) (hc : C.IsSymm) :
    coneP s G v (amp a G v C) = foil a C := by
  rw [amp,ite_eq_left hv]
  exact solve_gather hv h (hum_foil a hc)

end

/-! ## Liftability -/

section
variable {A B : Type} [Reps A B] {U : Set A}
  {k : A → Tone} {f g : A → MF}

section
omit [Request] [Design] [Forecast]

lemma rows_tint {m : A → Scalar} (hm : Rows m U) (hf : Rows f U) :
    Rows (fun i => tinting (m i) (f i)) U :=
  hm.smul hf

lemma rows_sub (hf : Rows f U) (hg : Rows g U) : Rows (fun i => f i - g i) U :=
  hf.sub hg

lemma rows_add (hf : Rows f U) (hg : Rows g U) : Rows (fun i => f i + g i) U :=
  hf.add hg

lemma rows_congr (hf : Rows f U) (he : Set.EqOn f g U) : Rows g U :=
  hf.congr fun x hx => congrFun (he hx.1) x.2

end

variable [ArcTheory] [ElemTheory]

lemma rows_wave (d : Dial s) (hk : LiftsOn k U) (t) :
    Rows (fun i => crest (carrier s (k i)) t) U :=
  let l : LiftsOn (fun x : A × K4 => k x.1) (U ×ˢ Set.univ) :=
    hk.comp (.fst .id) (fun _ h => h.1)
  let r : LiftsOn (fun x : A × K4 => x.2) (U ×ˢ Set.univ) := .snd .id
  ((LiftsOn.const t).mul (((l.fst.fst.fst.mul (r.apply 0)).add
    (l.fst.fst.snd.mul (r.apply 1))).add
    ((l.snd.fst.mul (r.post (uniform_tin d).lifts)).add
      ((l.fst.snd.add l.snd.snd).mul (r.apply 3))))).phase

variable [TransferTheory] [FilterTheory] [ProfileTheory]

lemma rows_shell (h : Calm s G) (hk : LiftsOn k U) (hv : ∀ i ∈ U, Hot d (k i))
    (hf : ∀ i ∈ U, Hum a (f i)) (hl : Rows f U) :
    Rows (fun i => shell s G (k i) (f i)) U := by
  have l : LiftsOn (fun x : A × K4 => k x.1) (U ×ˢ Set.univ) :=
    hk.comp (.fst .id) (fun _ h => h.1)
  have r : LiftsOn (fun x : A × K4 => x.2) (U ×ˢ Set.univ) := .snd .id
  have hp : Rows (fun i => spike s (k i)) U := by
    apply LiftsOn.pi
    intro i
    fin_cases i
    · exact l.fst.fst.fst
    · exact l.fst.fst.snd
    · exact l.snd.fst.mul ((r.apply 3).post (uniform_reed d).lifts)
    · exact (l.snd.fst.mul (r.post (uniform_nudge d).lifts)).add (l.fst.snd.add l.snd.snd)
  have x : Rows (fun i => pick s (k i)) U := LiftsOn.pi (fun j => (hp.apply j).ofK)
  have hi : LiftsOn (fun y : A × K4 => (G.gc y.2)⁻¹) (U ×ˢ Set.univ) :=
    .matrix fun i j => r.post ((Quiet.inv i j).uniform h).lifts
  have hdr : Rows (fun i => drum s G (k i)) U :=
    LiftsOn.sum (s:=Finset.univ) fun i _ => (x.apply i).mul ((hi.mulVec x).apply i)
  exact (hdr.inv fun y hy =>
    let ⟨_,hz⟩ := (hv y.1 hy.1).size
    (hz.drum_exact h _).ne_zero).smul
    (dais_undress.rows h a.slow (fun i hi => (hf i hi).uniform) hl)

lemma rows_residue (h : Calm s G) (hk : LiftsOn k U) (hv : ∀ i ∈ U, Hot d (k i))
    (hf : ∀ i ∈ U, Hum a (f i)) (hl : Rows f U) :
    Rows (fun i => residue s G (k i) (f i)) U := by
  unfold residue coneP castP
  exact rows_sub hl (rows_tint (rows_wave d hk (-1)) (dais_P.rows h d.geo_rad
    (fun i hi => ((hf i hi).shell (hv i hi) h).play (hv i hi))
    (rows_tint (rows_wave d hk 1) (rows_shell h hk hv hf hl))))

variable [IntegrationTheory] [GenericTheory]

lemma rows_gather (h : Calm s G) (hk : LiftsOn k U) (hv : ∀ i ∈ U, Hot d (k i))
    (hf : ∀ i ∈ U, Hum a (f i)) (hl : Rows f U)
    (hp : ∀ i ∈ U, Price p (f i)) :
    Rows (fun i => gather a G (k i) (f i)) U := by
  let F (n : ℕ) (i : A) := (spin s G (k i) (f i))^[n] 0
  have hb (i) (hi : i ∈ U) := basin_spin (hv i hi) h (hf i hi)
  have hF (n) : Rows (F n) U := by
    induction n with
    | zero => exact LiftsOn.const 0
    | succ n ih =>
      have hh (i) (hi : i ∈ U) : Hum a (F n i) :=
        (hb i hi).mapsTo.iterate n Hum.zero
      have e : F (n+1) = fun i => spin s G (k i) (f i) (F n i) :=
        funext fun i => Function.iterate_succ_apply' ..
      rw [e]
      unfold spin
      exact rows_add hl (rows_residue h hk hv hh ih)
  apply LiftsOn.limit
  intro q
  obtain ⟨n,hn⟩ := exists_nat_gt ((q-p)/(d.w-a.e))
  refine ⟨_,hF n, fun (i,X) hix => ?_⟩
  have hi := hix.1
  have hz : Price p (spin s G (k i) (f i) 0 - 0) := by
    rw [spin_zero a (hv i hi) h, sub_zero]; exact hp i hi
  have hc := (hb i hi).price_iterate (lip_spin a (hv i hi) h _) Hum.zero hz n
  have he := (div_lt_iff₀ (sub_pos.mpr a.top)).mp hn
  exact (hc.sub_symm.mono (show q ≤ _ by linarith)) X

lemma rows_amp (a : Hatch d) (h : Calm s G)
    {c : A → Mat} (hk : LiftsOn k U) (hc : LiftsOn c U)
    (hv : ∀ i ∈ U, c i ≠ 0 → Hot d (k i)) (hs : ∀ i ∈ U, (c i).IsSymm) :
    Rows (fun i => amp a G (k i) (c i)) U := by
  refine (Reed.Film.cart hc).upgrade (cost:=0)
    (fun i hi p hp => (price_amp a h _ (hs i hi) hp).mono (by simp)) ?_
  intro V hV hn p hp
  have hz (i) (hi : i ∈ V) := hv i (hV hi) (hn i hi)
  have hu (i) (hi : i ∈ V) := hum_foil a (hs i (hV hi))
  have hl : Rows (fun i => foil a (c i)) V :=
    (LiftsOn.id.snd.post a.uniform.lifts).smul (hc.comp (.fst .id) fun _ hx => hV hx.1)
  have hg := rows_gather h (hk.mono hV) hz hu hl (fun i hi => price_foil a (hp i hi))
  refine rows_congr (rows_shell h (hk.mono hV) hz
    (fun i hi => hum_gather (hz i hi) h (hu i hi)) hg) ?_
  intro i hi
  dsimp only
  rw [amp,ite_eq_left (hz i hi)]

end

/-! ## Returning to pitched fields -/

abbrev buzz (a : Hatch d) (G : Rest) (v : Tone) (C : Mat) :=
  tinting (wave s v) (amp a G v C)

lemma cast_wave (d : Dial s) (v) {t} (ht : Price (foot s) t) (u) :
    castAt s (wave s v) t u = KC.phase (v.r*t) * KC.phase (v.m*u) := by
  have hx : shot s.ξ t u ∈ bank (foot s) :=
    d.price_lane.mp (by rw [lane_shot d]; exact ht)
  rw [castAt,wave,crest,one_mul,carrier,tin_eq hx,lane_shot d]
  change KC.phase (v.b*0+v.q*0+(v.r*t+v.m*u)) = _
  simp [KC.phase_add]

lemma Hot.fine [ElemTheory] (hv : Hot d v) {t} (ht : Price (foot s) t) :
    Fine s (wave s v) t d.R := by
  intro u
  refine ((((uniform_phase hv.rad).hol t).comp Hol.id.fst (fun _ h => h.1)).mul
    (((uniform_phase hv.ang).hol u).comp Hol.id.snd (fun _ h => h.2))).congr ?_
  rintro ⟨t',u'⟩ hx
  have he : High d.R (t'-t) := hx.1
  have he' := (he.price.mono d.foot_rad).add ht
  rw [sub_add_cancel] at he'
  exact (cast_wave d v he' u').symm

section
variable [ElemTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]

lemma Hot.tall_wave (hv : Hot d v) {t} (ht : Price (foot s) t) :
    Tall v.lab.ell d.w (castAt s (wave s v) t) := by
  let k : Zed := ⟨v.k,hv.int⟩
  have e : castAt s (wave s v) t = KC.phase (v.r*t) • Key.tone v.lab.ell k :=
    funext (cast_wave d v ht)
  rw [e]
  apply Tall.smul
  have hl : Lifts (Key.tone v.lab.ell k) := (uniform_phase hv.ang).lifts
  refine (Tall.iff hl (hv.cheap.snd.mono (neg_le_neg d.base))).mpr ?_
  intro j hj
  have h₁ : j ≠ k := by rintro rfl; exact hv.tall hj
  have h₂ : -j ≠ k := fun e =>
    hv.tall (show Price _ k.val from e ▸ (show Price _ (-j).val from hj.neg))
  rw [Key.coeff_eq,Key.scan_tone,Key.scan_tone,ite_eq_right h₁,ite_eq_right h₂]
  simp [Key.mix]

variable [ArcTheory]

lemma Hum.ready (hf : Hum a f) (hv : Hot d v) :
    Ready d v.lab (tinting (wave s v) f) := by
  have fl : Flo v.lab (tinting (wave s v) f) := by
    simpa using (flo_wave hv).smul hf.still.flo
  refine ⟨hv.cheap,⟨fun i j => Ear.build ((hf.play hv).entry i j).lifts
    (fl.entry i j) ?_ ?_ ?_⟩,hf.sym.smul _⟩
  · intro X hx
    simp [tinting,hf.house hx]
  · intro t ht u
    exact (hv.fine ht u).mul
      ((slow_cone ((hf.uniform.entry i j).mono' a.top.le) ht).mono d.cap le_rfl u)
  · intro t ht
    have hc := slow_cone ((hf.uniform.entry i j).mono' a.top.le) ht
    have hg := (hv.tall_wave ht).mul (cast_periodic d (hf.still.entry i j) t)
      (cast_uniform d (hf.uniform.entry i j).lifts hc)
    rw [mul_comm] at hg
    exact hg

end

section

lemma buzz_cold (a : Hatch d) (h : ¬Hot d v) (G C) : buzz a G v C = 0 := by
  funext X
  simp [buzz,tinting,amp,h]

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

lemma buzz_ready [FourierTheory] (a : Hatch d) (h : Calm s G)
    (hv : Cheap s v.lab) (hc : C.IsSymm) :
    Ready d v.lab (buzz a G v C) := by
  by_cases hh : Hot d v
  · exact (hum_amp a h v hc).ready hh
  · rw [buzz_cold a hh]
    exact ⟨hv,.zero,.zero⟩

lemma buzz_right (a : Hatch d) (h : Calm s G)
    (hv : C ≠ 0 → Hot d v) (hc : C.IsSymm) :
    P G (buzz a G v C) = tinting (wave s v) (foil a C) := by
  by_cases hh : Hot d v
  · have e := solve_amp a h hh hc
    unfold coneP at e
    rw [buzz,wave,castP_eq,e]
  · have e := not_ne_iff.mp (mt hv hh)
    rw [buzz_cold a hh,dais_P.zero h,e]
    funext X
    simp [tinting,foil]

lemma buzz_off (a : Hatch d) (h : Calm s G) (v) (hc : C.IsSymm) :
    Set.EqOn (buzz a G v C) 0 a.zoneᶜ :=
  off_tinting _ (hum_amp a h v hc).off

lemma buzz_price (a : Hatch d) (h : Calm s G) (v) (hc : C.IsSymm) (hp : Price p C) :
    Price p (buzz a G v C) :=
  price_crest _ _ (price_amp a h v hc hp)

lemma buzz_rows (a : Hatch d) (h : Calm s G) {A B : Type} [Reps A B] {U : Set A}
    {k : A → Tone} {c : A → Mat} (hk : LiftsOn k U) (hc : LiftsOn c U)
    (hv : ∀ i ∈ U, c i ≠ 0 → Hot d (k i)) (hs : ∀ i ∈ U, (c i).IsSymm) :
    Rows (fun i => buzz a G (k i) (c i)) U :=
  rows_tint (rows_wave d hk 1) (rows_amp a h hk hc hv hs)

end

end

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Joint pitched Fourier expansion -/

variable {s : Stage} {d : Dial s}

/-- Frequency measures. -/
abbrev wall (s : Stage) := mon (-bill s)
abbrev lattice (s : Stage) := gridBoxZ (-wall s) (wall s)
abbrev line (s : Stage) := boxZ (-wall s) (wall s)

def octave (s : Stage) (l : Label) (f : Scalar) (k t : K) : KC :=
  fourierCoeffZ (Key.strip l.ell (castAt s f t)) k

def flake (s : Stage) (l : Label) (f : Scalar) (k r : K) : KC :=
  KC.ofK (fourierScale K) * fourierZ (octave s l f k) r

abbrev note (l : Label) (k r : K) : Tone := (l, r, k)

variable {l : Label} {p : ℝ}

lemma wall_pos (s) : 0 < wall s := mon_pos _

lemma lattice_int {k : K} (hk : k ∈ (lattice s).set) : IntK k :=
  (mem_gridBoxZ_set_k.mp hk).1

lemma wall_contains {r} (hr : Price (-d.R) r) :
    -wall s ≤ r ∧ r ≤ wall s :=
  abs_le.mp (hr.high (neg_lt_neg d.upper)).abs_lt_mon.le

lemma wall_le (s) : Cart.LE (-wall s) (wall s) :=
  fun _ => (show -wall s ≤ wall s from neg_le_self (wall_pos s).le)

lemma mass_line (s) : Price (-bill s) (line s).mass := by
  rw [line, boxZ_mass_k]
  exact (Price.mon _).sub (Price.mon _).neg

lemma mass_lattice [IntegrationTheory] (s) : Price (-bill s) (lattice s).mass := by
  have hn : 0 ≤ (wall s).floor := IntK.zero.le_floor_iff.mpr (wall_pos s).le
  have hp : Price (-bill s) (wall s).floor := (Price.mon _).of_le hn (K.floor_le _)
  rw [lattice, gridBoxZ_mass_k, neg_neg, max_eq_right (by linarith)]
  exact (hp.add hp).add (Price.one.mono (neg_nonpos.mpr (bill_pos s).le))

lemma cheap_note (d : Dial s) (hl : Cheap s l) : Price (-d.w) l.ell :=
  hl.snd.mono (neg_le_neg d.base)

lemma cheap_level (d : Dial s) (hl : Cheap s l) : Price (-s.bandN) l.ell :=
  (cheap_note d hl).mono (neg_le_neg d.cap)

section
omit [Request] [Design] [Forecast]
variable {A B D E R S T W : Type} [Reps A R] [Reps B S] [Reps D T] [Reps E W]
  {U : Set D} {V : Set E}
omit [Zoom] in
lemma reindex_rows {f : D → A → B} (hf : Rows f U)
    {i : E → D} (hi : LiftsOn i V) (he : Set.MapsTo i V U) :
    Rows (fun x => f (i x)) V :=
  hf.evalOn (hi.comp (.fst .id) (fun _ h => h.1)) (.snd .id) fun _ h => he h.1

omit [Zoom] in
lemma const_rows {f : A → B} (hf : Lifts f) : Rows (fun _ => f) U :=
  LiftsOn.id.snd.post hf

end

section
variable {f : Scalar} {t k r : K}

lemma octave_support (d : Dial s) (hs : House (foot s) f) (hn : octave s l f k t ≠ 0) :
    Price (foot s) t := by
  by_contra e
  apply hn
  rw [octave,hs.cast_zero d e]
  rw [show Key.strip l.ell 0 = fun _ => 0 from funext fun _ => mul_zero _,fourierCoeffZ_zero]

lemma octave_high [ElemTheory] (hf : Ear d l f) (hl : Cheap s l)
    (hk : IntK k) (hn : octave s l f k t ≠ 0) :
    ¬Price (-d.w) k := by
  let j : Zed := ⟨k,hk⟩
  intro e
  apply hn
  change Key.scan _ _ j = 0
  rw [Key.scan_eq]
  have hu := Key.uniform_tone (k:= -j) (cheap_note d hl).neg e.neg
  exact hf.tall t _ ⟨⟨_,hu⟩,Key.tone_shift _ _⟩ hu

variable [FourierTheory]

section
variable {A B : Type} [Reps A B] {U : Set A} {m : A → Label}
  {j x : A → K} {g : A → Scalar}

lemma liftsOn_octave (d : Dial s) (hf : Rows g U) (hm : LiftsOn m U)
    (hj : LiftsOn j U) (hx : LiftsOn x U) :
    LiftsOn (fun i => octave s (m i) (g i) (j i) (x i)) U :=
  liftsOn_fourierCoeffZ
    ((((hm.snd.neg.comp (.fst .id) (fun _ h => h.1)).mul
      ((LiftsOn.const _).mul (.snd .id))).phase).mul
      (hf.evalOn (.fst .id) (liftsOn_shot d.grid
        (hx.comp (.fst .id) fun _ h => h.1) ((LiftsOn.const _).mul (.snd .id))) fun _ h => h.1))
    hj

lemma liftsOn_flake (d : Dial s) (hf : Rows g U) (hm : LiftsOn m U)
    (hj : LiftsOn j U) (hx : LiftsOn x U) (hs : ∀ i ∈ U, House (foot s) (g i)) :
    LiftsOn (fun i => flake s (m i) (g i) (j i) (x i)) U :=
  (LiftsOn.const _).mul (liftsOn_fourierZ
    (liftsOn_octave d (reindex_rows hf (.fst .id) (fun _ h => h.1))
      (hm.comp (.fst .id) (fun _ h => h.1))
      (hj.comp (.fst .id) (fun _ h => h.1)) (.snd .id))
    ⟨_, fun i hi _ => octave_support d (hs i hi)⟩ hx)

end

lemma price_octave (hf : Ear d l f) (hp : Price p f) (k t) : Price p (octave s l f k t) :=
  price_fourierCoeffZ
    ((Key.strip_lifts _ (hf.cast _).lifts).mono (Set.subset_univ _))
    (fun _ _ => ((Price.phase _).mul (hp _)).mono (by simp)) _

lemma lifts_octave (hf : Ear d l f) (k) : Lifts (octave s l f k) :=
  liftsOn_octave d (const_rows hf.lifts) (.const _) (.const k) .id

lemma price_flake (hf : Ear d l f) (hp : Price p f) (k r) : Price p (flake s l f k r) := by
  have j := price_fourierZ (lifts_octave hf k)
    (fun _ => octave_support d hf.house) (price_octave hf hp k) r
  exact ((ExactPrice.fourierScale K).price.ofK.mul j).mono
    (by rw [zero_add]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (foot_pos s).le))

omit [Request] [Design] [Forecast] in
private lemma arc_oct {m : K} {g : K → K → KC} (hr : ∀ t, Round m (g t))
    (ha : ∀ u, Arc (fun t => g t u)) (hk : IntK k) :
    Arc (fun t => fourierCoeffZ (Key.strip m (g t)) k) := by
  refine (arc_iff_fourierCoeffZ
    (fun t _ => Key.strip_lifts m (hr t).reg.lifts)
    (fun t _ => Key.strip_periodic (hr t))).mp ?_ k (cartInt_k.mpr hk)
  intro u
  unfold Key.strip
  exact (Arc.const _).mul (ha _)

lemma hol_octave (hf : Ear d l f) (hk : IntK k) (t) :
    Hol (octave s l f k) (disc d.R t) := by
  unfold octave
  intro g hg he
  dsimp only
  refine arc_oct (fun x => hf.round (g x)) ?_ hk
  intro u
  rw [show castAt s f = fun x y => pitched s f (x,y) from rfl]
  exact hf.fine t u (hg.pair (.const u)) (fun _ hx => ⟨he hx,mem_disc_self⟩)

omit [FourierTheory] in
lemma bound_octave (hf : Ear d l f) (k) : BoundSupportZ (octave s l f k) :=
  ⟨_, fun _ => octave_support d hf.house⟩

lemma radial_spec (hf : Ear d l f) (hk : IntK k) :
    ∀ r, fourierZ (octave s l f k) r ≠ 0 → Price (-d.R) r :=
  (hol_iff_fourierZ (lifts_octave hf k) (bound_octave hf k)).mp (hol_octave hf hk)

variable [ElemTheory]

lemma octave_width (hf : Ear d l f) (hl : Cheap s l)
    (hk : IntK k) (hn : octave s l f k t ≠ 0) :
    Price (-s.bandN) k :=
  let hu := Key.strip_uniform (cheap_level d hl) (hf.cast t)
  (hol_iff_fourierCoeffZ hu.lifts (Key.strip_periodic (hf.round t))).mp
    hu.hol k (cartInt_k.mpr hk) hn

lemma hot_flake (hf : Ear d l f) (hl : Cheap s l)
    (hk : IntK k) (hn : flake s l f k r ≠ 0) :
    Hot d (note l k r) := by
  have hc : fourierZ (octave s l f k) r ≠ 0 :=
    fun e => hn (by rw [flake,e,mul_zero])
  obtain ⟨t,ht⟩ : ∃ t, octave s l f k t ≠ 0 := by
    by_contra! e
    exact hc (by rw [funext e,fourierZ_zero])
  exact ⟨hl,hk,octave_high hf hl hk ht,octave_width hf hl hk ht,radial_spec hf hk r hc⟩

end

section
variable {f : Scalar} {k : K} [IntegrationTheory] [FourierTheory]

lemma radial_sum (hf : Ear d l f) (hk : IntK k) (t) :
    (∫ᶻ r, KC.phase (r*t) * flake s l f k r ∂line s) = octave s l f k t := by
  have hl := lifts_octave hf k
  have hb := bound_octave hf k
  have e := congrFun (fourierInvZ_fourierZ hl hb ⟨_, radial_spec hf hk⟩) t
  rw [fourierInvZ_apply] at e
  simp only [pairZ_k,smul_eq_mul,KC.smul_def] at e
  rw [volumeZ_eq_boxZ _ (wall_le s), ← integralZ_const_mul_c] at e
  · refine Eq.trans (integralZ_congr ?_) e
    intro r _
    dsimp only
    rw [flake,mul_comm r,mul_left_comm]
  · intro r hr
    rw [boxZ_set_k]
    exact Set.Icc_subset_uIcc (wall_contains (radial_spec hf hk r
      (fun e => hr (by rw [e,mul_zero]))))
  · exact (((LiftsOn.const _).mul .id).phase).mul (lifts_fourierZ hl hb)

variable [ElemTheory]

lemma angular_sum (hf : Ear d l f) (hl : Cheap s l) (t u) :
    (∫ᶻ k, KC.phase ((l.ell+k)*u) * octave s l f k t ∂lattice s) =
      castAt s f t u := by
  let x := u/(2*K.pi)
  let b := Key.strip l.ell (castAt s f t)
  have hx : 2*K.pi*x = u := mul_div_cancel₀ u
    (mul_ne_zero (by norm_num) K.pi_ne_zero)
  have hu : UniformZ s.bandN b :=
    Key.strip_uniform (cheap_level d hl) (hf.cast t)
  have e := congrFun (synthZ_fourierCoeffZ_of_hol hu.lifts
    (Key.strip_periodic (hf.round t)) hu.hol) x
  rw [synthZ_apply] at e
  simp only [waveZ, pairZ_k, smul_eq_mul] at e
  have lft : Lifts (fun k => KC.wave (k*x) * fourierCoeffZ b k) :=
    (LiftsOn.id.mul (.const _)).wave.mul (lifts_fourierCoeffZ hu.lifts)
  rw [gridZ_eq_gridBoxZ (a:= -wall s) (b:= wall s)
    (lft.mono (Set.subset_univ _)) (fun k hk hn =>
      mem_gridBoxZ_set_k.mpr ⟨cartInt_k.mp hk,
        wall_contains (d:=d) ((octave_width hf hl (t:=t) (cartInt_k.mp hk)
          (right_ne_zero_of_mul hn)).mono (neg_le_neg d.row))⟩)] at e
  have ee := congrArg (KC.phase (l.ell*u) * ·) e
  dsimp only [b] at ee
  rw [Key.strip, hx, ← mul_assoc, ← KC.phase_add, neg_mul,
    add_neg_cancel, KC.phase_zero, one_mul, ← integralZ_const_mul_c] at ee
  refine Eq.trans (integralZ_congr ?_) ee
  intro k _
  dsimp only
  rw [KC.wave, mul_left_comm (2*K.pi) k, hx, ← mul_assoc, ← KC.phase_add, add_mul]
  rfl

lemma panel_sum (a : Hatch d) (hf : Ear d l f) (hl : Cheap s l) (X) :
    (∫ᶻ k, (∫ᶻ r, wave s (note l k r) X * (a.pane X * flake s l f k r) ∂line s) ∂lattice s)
      = a.pane X * f X := by
  by_cases hx : X ∈ a.zone
  case neg => simp [a.zero hx]
  let t := lane s X
  let u := X 3
  let c := KC.phase (l.b*X 0+l.q*X 1)
  have ef : f X = c * castAt s f t u := by
    have e := hf.flo (shot s.ξ t u) (X 0) (X 1) 0 IntK.zero
    have hx' : shot s.ξ t u + shift4 (X 0) (X 1) 0 = X := by
      unfold shot
      rw [show t*s.ξ u = X 2 from d.grid.slope_mul _]
      funext i; fin_cases i <;> simp [section4,shift4,u]
    rw [hx',ph,mul_zero,mul_zero,add_zero] at e
    exact e
  have ew (k r) : wave s (note l k r) X =
      (c * KC.phase ((l.ell+k)*u)) * KC.phase (r*t) := by
    rw [wave,crest,one_mul,carrier,tin_eq (a.inside hx),add_comm (_ * lane s X),
      ← add_assoc, KC.phase_add, KC.phase_add]
  rw [ef,← angular_sum hf hl t u, ← mul_assoc, ← integralZ_const_mul_c]
  apply integralZ_congr
  intro k hk
  dsimp only
  rw [← radial_sum hf (lattice_int hk), ← mul_assoc, ← integralZ_const_mul_c]
  apply integralZ_congr
  intro r _
  dsimp only
  rw [ew]
  ring

end

/-! ## Synthesis -/

variable {G : Rest} {a : Hatch d} {f : MF} {k r : K}

structure Cycle (a : Hatch d) (G : Rest) (l : Label) (f F : MF) (p : ℝ) : Prop where
  ready : Ready d l f
  right : P G f = F
  off : Set.EqOn f 0 a.zoneᶜ
  price : Price p f

abbrev blend (μ : MeasureZ K) (f : K → MF) : MF :=
  fun X => ∫ᶻ r, f r X ∂μ

def frost (s : Stage) (l : Label) (f : MF) (k r : K) : Mat :=
  Matrix.of fun i j => flake s l (fun X => f X i j) k r

def spring (a : Hatch d) (G : Rest) (l : Label) (f : MF) (k r : K) : MF :=
  buzz a G (note l k r) (frost s l f k r)

def seed (a : Hatch d) (l : Label) (f : MF) (k r : K) : MF :=
  tinting (wave s (note l k r)) (foil a (frost s l f k r))

abbrev wheel (a : Hatch d) (G : Rest) (l : Label) (f : MF) (k : K) : MF :=
  blend (line s) (spring a G l f k)

def turner (G : Rest) (a : Hatch d) (l : Label) (f : MF) : MF :=
  blend (lattice s) (wheel a G l f)

lemma Cycle.weaken {F q} (h : Cycle a G l f F p) (hq : q ≤ p) :
    Cycle a G l f F q :=
  { h with price := h.price.mono hq }

lemma frost_sym (hf : Ready d l f) (k r) : (frost s l f k r).IsSymm := by
  ext i j : 1
  simp only [frost, Matrix.transpose_apply, Matrix.of_apply]
  rw [show (fun X => f X j i) = fun X => f X i j from funext (fun X => (hf.sym X).apply ..)]

omit [Request] [Design] [Forecast] in
lemma rows_blend [GenericTheory] {A B : Type} [Reps A B] {μ : MeasureZ K} [μ.Finite]
    {v : A → K → MF} {U : Set A} (hv : Rows (fun x => v x.1 x.2) (U ×ˢ μ.set)) :
    Rows (fun i => blend μ (v i)) U :=
  LiftsOn.integralZ_finite
    (hv.evalOn (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id))
      fun _ hx => ⟨hx.1.1,hx.2⟩)

variable [ElemTheory] [IntegrationTheory]

section
variable [FourierTheory]

omit [IntegrationTheory] in
lemma frost_hot (hf : Ready d l f) (hk : IntK k) (hn : frost s l f k r ≠ 0) :
    Hot d (note l k r) := by
  by_contra he
  apply hn
  ext i j : 1
  exact not_ne_iff.mp (mt (hot_flake (hf.chime.entry i j) hf.cheap hk) he)

lemma seed_sum (hf : Ready d l f) (a : Hatch d) :
    blend (lattice s) (fun k => blend (line s) (seed a l f k)) = a.panel f := by
  funext X
  ext i j : 1
  simp only [blend, integral_entry]
  exact panel_sum a (hf.chime.entry i j) hf.cheap X
end

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [GenericTheory]

lemma cycle_blend {μ : MeasureZ K} [μ.Finite] {q} (hq : Price q μ.mass)
    (h : Calm s G) (hl : Cheap s l) {v F : K → MF} (hv : Rows v μ.set)
    (hc : ∀ i ∈ μ.set, Cycle a G l (v i) (F i) p) :
    Cycle a G l (blend μ v) (blend μ F) (q+p) where
  ready := by
    refine ⟨hl, .integral hv (fun i hi => (hc i hi).ready.chime), fun X => ?_⟩
    ext i j : 1
    simp only [blend, Matrix.transpose_apply, integral_entry]
    exact integralZ_congr fun r hr => ((hc r hr).ready.sym X).apply ..
  right := by
    unfold blend
    rw [dais_P.integral h d.geo_rad (fun i hi => (hc i hi).ready.uniform) hv]
    funext X
    exact integralZ_congr fun i hi => congrFun (hc i hi).right X
  off X hx := by
    simp only [blend,Pi.zero_apply]
    refine Eq.trans (integralZ_congr (g:=fun _ => 0) (fun i hi => (hc i hi).off hx)) ?_
    simp
  price X := price_integralZ_finite hq (hv.evalOn .id (.const X) fun _ hi => hi)
    (fun i hi => (hc i hi).price X)

variable [FourierTheory]

lemma cycle_spring (h : Calm s G) (hf : Ready d l f) (hp : Price p f)
    (hk : IntK k) (r) :
    Cycle a G l (spring a G l f k r) (seed a l f k r) p :=
  let hs := frost_sym hf k r
  ⟨buzz_ready (v:=note l k r) a h hf.cheap hs, buzz_right a h (frost_hot hf hk) hs,
    buzz_off a h _ hs, buzz_price a h _ hs
      (fun i j => price_flake (hf.chime.entry i j) (fun X => hp X i j) k r)⟩

section
variable {A B : Type} [Reps A B] {U : Set A}
  {m : A → Label} {j y : A → K} {g : A → MF}

lemma spring_rows (h : Calm s G) (a : Hatch d)
    (hm : LiftsOn m U) (hf : Rows g U) (hv : ∀ i ∈ U, Ready d (m i) (g i))
    (hj : LiftsOn j U) (hi : ∀ i ∈ U, IntK (j i)) (hy : LiftsOn y U) :
    Rows (fun i => spring a G (m i) (g i) (j i) (y i)) U := by
  have hx : LiftsOn (fun i => frost s (m i) (g i) (j i) (y i)) U :=
    .matrix fun b c => liftsOn_flake d (hf.entry b c) hm hj hy
      (fun i hi => ((hv i hi).chime.entry b c).house)
  unfold spring
  exact buzz_rows a h (hm.pair (hy.pair hj)) hx
    (fun i hu => frost_hot (hv i hu) (hi i hu)) (fun i hu => frost_sym (hv i hu) _ _)

lemma wheel_rows (h : Calm s G) (a : Hatch d)
    (hm : LiftsOn m U) (hf : Rows g U) (hv : ∀ i ∈ U, Ready d (m i) (g i))
    (hj : LiftsOn j U) (hi : ∀ i ∈ U, IntK (j i)) :
    Rows (fun i => wheel a G (m i) (g i) (j i)) U := by
  unfold wheel
  exact rows_blend (spring_rows h a (hm.comp (.fst .id) fun _ hx => hx.1)
    (reindex_rows hf (.fst .id) fun _ hx => hx.1) (fun _ hx => hv _ hx.1)
    (hj.comp (.fst .id) fun _ hx => hx.1) (fun _ hx => hi _ hx.1) (.snd .id))

lemma turner_rows (h : Calm s G) (a : Hatch d)
    (hm : LiftsOn m U) (hf : Rows g U) (hv : ∀ i ∈ U, Ready d (m i) (g i)) :
    Rows (fun i => turner G a (m i) (g i)) U := by
  unfold turner
  exact rows_blend (wheel_rows h a (hm.comp (.fst .id) fun _ hx => hx.1)
    (reindex_rows hf (.fst .id) fun _ hx => hx.1) (fun _ hx => hv _ hx.1)
    (.snd .id) (fun _ hx => lattice_int hx.2))

end

lemma cycle_wheel (h : Calm s G) (hf : Ready d l f) (hp : Price p f) (hk : IntK k) :
    Cycle a G l (wheel a G l f k) (blend (line s) (seed a l f k)) (-bill s + p) := by
  unfold wheel
  exact cycle_blend (mass_line s) h hf.cheap
    (spring_rows h a (.const _) (const_rows hf.chime.lifts) (fun _ _ => hf)
      (.const k) (fun _ _ => hk) .id)
    (fun i _ => cycle_spring h hf hp hk i)

lemma cycle_turner (h : Calm s G) (a : Hatch d) (hf : Ready d l f) (hp : Price p f) :
    Cycle a G l (turner G a l f) (a.panel f) (p - 4*bill s) := by
  rw [← seed_sum hf a]
  unfold turner
  exact (cycle_blend (mass_lattice s) h hf.cheap
    (wheel_rows h a (.const _) (const_rows hf.chime.lifts) (fun _ _ => hf)
      .id (fun _ hi => lattice_int hi))
    (fun _ hi => cycle_wheel h hf hp (lattice_int hi))).weaken (by linarith [bill_pos s])

/-- Synthesis completes the localized solver interface. -/
def motor (d : Dial s) : Motor d where
  op := turner
  ready a h hf :=
    let ⟨_,hp⟩ := hf.profile.exists_price
    (cycle_turner h a hf hp).ready
  right a h hf :=
    let ⟨_,hp⟩ := hf.profile.exists_price
    (cycle_turner h a hf hp).right
  off a h hf :=
    let ⟨_,hp⟩ := hf.profile.exists_price
    (cycle_turner h a hf hp).off
  price a := fun h hf hp => (cycle_turner h a hf hp).price
  rows a := fun h hm hf hv _ => turner_rows h a hm hf hv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct
