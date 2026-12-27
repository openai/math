module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.RescaleTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SumTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.Preserves

/-!
# Transport of section splittings

`Epic` and `ESES` transport by push, sum and common rescaling, with
their (independent) splitting tameness. Only statements about the
actual splittings, not the forward maps.
-/

@[expose] public noncomputable section

universe v v' u₀ u₁

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide

variable {C : Type u₀} {D : Type u₁} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
variable {V I : Type} [Nonempty V] {u : I → ℝ} {h : V → ℝ}
variable {T : TameSys C} {S : TameSys D}

/-- Transport to a definitionally different arrow pair, keeping
reverse arrows definitionally unchanged. -/
def Splitting.withPair {A B C' : C} {f f' : A ⟶ B} {g g' : B ⟶ C'}
    (w : Splitting f g) (e : f' = f) (e' : g' = g) : Splitting f' g' where
  r := w.r
  s := w.s
  i_r := by rw [e,w.i_r]
  s_p := by rw [e',w.s_p]
  total := by rw [e,e',w.total]
  zero := by rw [e,e',w.zero]


def withSplitEpi {A B : C} {f f' : A ⟶ B} (w : SplitEpi f) (e : f' = f) : SplitEpi f' :=
  ⟨w.section_, by rw [e,w.id]⟩

/-! ### Rescale -/

omit [Nonempty V] in
lemma Dilation.inflate {a : Pole V} {c : ℝ} (d : Dilation) (h : d.down c ≤ deg a) :
    c ≤ deg (d.pole a) := by
  rw [d.deg_pole]; simpa using d.mono h

section
variable {X Y Z : Wide V C} {f : X ⟶ Y} {g : Y ⟶ Z}

def Epic.rescale (e : Epic f) (d : Dilation) : Epic (f.rescale d d) where
  fits := (f.rescale_fits_one d).mpr e.fits
  ceil := d.down e.ceil
  x := d.down_mono e.x
  y := d.down_mono e.y
  split ha := withSplitEpi (e.split (d.inflate ha)) (f.rescale_onE ..)

def ESES.rescale (e : ESES f g) (d : Dilation) : ESES (f.rescale d d) (g.rescale d d) where
  first := (f.rescale_fits_one d).mpr e.first
  second := (g.rescale_fits_one d).mpr e.second
  ceil := d.down e.ceil
  x := d.down_mono e.x
  y := d.down_mono e.y
  z := d.down_mono e.z
  split ha := (e.split (d.inflate ha)).withPair (f.rescale_onE ..) (g.rescale_onE ..)

@[simp] lemma Epic.rescale_ceil (e : Epic f) (d) : (e.rescale d).ceil = d.down e.ceil := rfl
@[simp] lemma ESES.rescale_ceil (e : ESES f g) (d) : (e.rescale d).ceil = d.down e.ceil := rfl

end

section
variable {X Y Z : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable {d : I → Dilation}

lemma Epic.Test.rescale {e : ∀ i, Epic (f i)} (he : Epic.Test T h u e) (md : Dilation.Soft u d) :
    Epic.Test T h u (fun i => (e i).rescale (d i)) where
  ceil := md.down he.ceil
  split ma ha := he.split (md.pole ma) (fun i => (d i).inflate (ha i))

lemma Epic.Tame.rescale {e : ∀ i, Epic (f i)} (he : Epic.Tame T h u e) (md : Dilation.Soft u d) :
    Epic.Tame T h u (fun i => (e i).rescale (d i)) :=
  fun _ _ r p => (he r p).rescale (md.reindex r p)

lemma ESES.Test.rescale {e : ∀ i, ESES (f i) (g i)} (he : ESES.Test T h u e) (md : Dilation.Soft u d) :
    ESES.Test T h u (fun i => (e i).rescale (d i)) where
  ceil := md.down he.ceil
  split ma ha :=
    let t := he.split (md.pole ma) (fun i => (d i).inflate (ha i))
    ⟨t.r,t.s⟩

lemma ESES.Tame.rescale {e : ∀ i, ESES (f i) (g i)} (he : ESES.Tame T h u e) (md : Dilation.Soft u d) :
    ESES.Tame T h u (fun i => (e i).rescale (d i)) :=
  fun _ _ r p => (he r p).rescale (md.reindex r p)
end

/-! ### Push -/

section
variable {X Y Z : Wide V C} {f : X ⟶ Y} {g : Y ⟶ Z}
variable (F : C ⥤ D) [F.Additive]
variable (xf : X.CanPush F) (yf : Y.CanPush F) (zf : Z.CanPush F)

def Epic.push (e : Epic f) : Epic (f.push F xf yf) where
  fits := e.fits.push F xf yf
  ceil := e.ceil
  x := e.x
  y := e.y
  split {a} ha := withSplitEpi ((e.split ha).map F) (f.push_onE F xf yf _ _ (e.fits.refl a))

def ESES.push (e : ESES f g) : ESES (f.push F xf yf) (g.push F yf zf) where
  first := e.first.push F xf yf
  second := e.second.push F yf zf
  ceil := e.ceil
  x := e.x
  y := e.y
  z := e.z
  split {a} ha := ((e.split ha).map F).withPair (f.push_onE F xf yf _ _ (e.first.refl a))
    (g.push_onE F yf zf _ _ (e.second.refl a))

@[simp] lemma Epic.push_ceil (e : Epic f) : (e.push F xf yf).ceil = e.ceil := rfl
@[simp] lemma ESES.push_ceil (e : ESES f g) : (e.push F xf yf zf).ceil = e.ceil := rfl

end

section
variable {X Y Z : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable {F : C ⥤ D} [F.Additive] (p : T.Preserves S F)
variable (xf : ∀ i, (X i).CanPush F) (yf : ∀ i, (Y i).CanPush F) (zf : ∀ i, (Z i).CanPush F)
include p

lemma Epic.Test.push {e : ∀ i, Epic (f i)} (he : Epic.Test T h u e)
    (hx : Wide.Test T h u X) (hy : Wide.Test T h u Y) :
    Epic.Test S h u (fun i => (e i).push F (xf i) (yf i)) where
  ceil := he.ceil
  split ma ha := p.map
    (hy.E ma (fun i => (e i).y.trans (ha i)))
    (hx.E ma (fun i => (e i).x.trans (ha i)))
    (he.split ma ha)

lemma Epic.Tame.push {e : ∀ i, Epic (f i)} (he : Epic.Tame T h u e)
    (hx : Wide.Tame T h u X) (hy : Wide.Tame T h u Y) :
    Epic.Tame S h u (fun i => (e i).push F (xf i) (yf i)) :=
  fun _ _ r t => (he r t).push p _ _ (hx r t) (hy r t)


lemma ESES.Test.push {e : ∀ i, ESES (f i) (g i)} (he : ESES.Test T h u e)
    (hx : Wide.Test T h u X) (hy : Wide.Test T h u Y) (hz : Wide.Test T h u Z) :
    ESES.Test S h u (fun i => (e i).push F (xf i) (yf i) (zf i)) where
  ceil := he.ceil
  split ma ha :=
    let x := hx.E ma (fun i => (e i).x.trans (ha i))
    let y := hy.E ma (fun i => (e i).y.trans (ha i))
    let z := hz.E ma (fun i => (e i).z.trans (ha i))
    let t := he.split ma ha
    ⟨p.map y x t.r,p.map z y t.s⟩

lemma ESES.Tame.push {e : ∀ i, ESES (f i) (g i)} (he : ESES.Tame T h u e)
    (hx : Wide.Tame T h u X) (hy : Wide.Tame T h u Y) (hz : Wide.Tame T h u Z) :
    ESES.Tame S h u (fun i => (e i).push F (xf i) (yf i) (zf i)) :=
  fun _ _ r t => (he r t).push p _ _ _ (hx r t) (hy r t) (hz r t)

end

/-! ### Sum -/

lemma le_of_ciSup {I : Type} [Finite I] {f : I → ℝ} {b : ℝ}
    (h : (⨆ i, f i) ≤ b) (i : I) : f i ≤ b :=
  (le_ciSup (Set.finite_range f).bddAbove i).trans h

section
variable (P : Pack C)
variable [Finite I] {X Y Z : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

def Epic.diag (e : ∀ i, Epic (f i)) : Epic (sum.diag P f) where
  fits := (sum.diag_fits ..).mpr fun i => (e i).fits
  ceil := ⨆ i, (e i).ceil
  x := ciSup_mono (Set.finite_range _).bddAbove fun i => (e i).x
  y := ciSup_mono (Set.finite_range _).bddAbove fun i => (e i).y
  split ha := withSplitEpi (P.diagSplitEpi fun i => (e i).split (le_of_ciSup ha i)) (sum.diag_onE ..)


def ESES.diag (e : ∀ i, ESES (f i) (g i)) : ESES (sum.diag P f) (sum.diag P g) where
  first := (sum.diag_fits ..).mpr fun i => (e i).first
  second := (sum.diag_fits ..).mpr fun i => (e i).second
  ceil := ⨆ i, (e i).ceil
  x := ciSup_mono (Set.finite_range _).bddAbove fun i => (e i).x
  y := ciSup_mono (Set.finite_range _).bddAbove fun i => (e i).y
  z := ciSup_mono (Set.finite_range _).bddAbove fun i => (e i).z
  split ha := (Splitting.diag P fun i => (e i).split (le_of_ciSup ha i)).withPair
    (sum.diag_onE ..) (sum.diag_onE ..)

@[simp] lemma Epic.diag_ceil (e : ∀ i, Epic (f i)) :
    (Epic.diag P e).ceil = ⨆ i, (e i).ceil := rfl

@[simp] lemma ESES.diag_ceil (e : ∀ i, ESES (f i) (g i)) :
    (ESES.diag P e).ceil = ⨆ i, (e i).ceil := rfl

end

open TameSys
variable [T.Law] {P : Pack C} [T.Packs P]
variable {J : I → Type} [∀ i, Finite (J i)]
variable {X Y Z : ∀ i, J i → Wide V C} {f : ∀ i j, X i j ⟶ Y i j} {g : ∀ i j, Y i j ⟶ Z i j}
variable (hc : Moderate u (fun i => Nat.card (J i)))
include hc


lemma Epic.Test.diag {e : ∀ i j, Epic (f i j)}
    (he : Epic.Test T h (fun p : Sigma J => u p.1) (fun p => e p.1 p.2))
    (hx : Wide.Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hy : Wide.Test T h (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2)) :
    Epic.Test T h u (fun i => Epic.diag P (e i)) where
  ceil := moderate_ciSup he.ceil
  split ma ha :=
    let a (p : Sigma J) := le_of_ciSup (ha p.1) p.2
    Packs.diag hc
      (hy.E (ma.comp _) (fun p => (e p.1 p.2).y.trans (a p)))
      (hx.E (ma.comp _) (fun p => (e p.1 p.2).x.trans (a p)))
      (he.split (ma.comp _) a)

lemma Epic.Tame.diag {e : ∀ i j, Epic (f i j)}
    (he : Epic.Tame T h (fun p : Sigma J => u p.1) (fun p => e p.1 p.2))
    (hx : Wide.Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hy : Wide.Tame T h (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2)) :
    Epic.Tame T h u (fun i => Epic.diag P (e i)) :=
  fun _ _ r p =>
    let q (x : Sigma (J ∘ r)) : Sigma J := ⟨r x.1,x.2⟩
    let p' := p.comp (fun x : Sigma (J ∘ r) => x.1)
    (he q p').diag ((hc.comp r).mono p) (hx q p') (hy q p')

lemma ESES.Test.diag {e : ∀ i j, ESES (f i j) (g i j)}
    (he : ESES.Test T h (fun p : Sigma J => u p.1) (fun p => e p.1 p.2))
    (hx : Wide.Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hy : Wide.Test T h (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2))
    (hz : Wide.Test T h (fun p : Sigma J => u p.1) (fun p => Z p.1 p.2)) :
    ESES.Test T h u (fun i => ESES.diag P (e i)) where
  ceil := moderate_ciSup he.ceil
  split ma ha :=
    let a (p : Sigma J) := le_of_ciSup (ha p.1) p.2
    let x := hx.E (ma.comp _) (fun p => (e p.1 p.2).x.trans (a p))
    let y := hy.E (ma.comp _) (fun p => (e p.1 p.2).y.trans (a p))
    let z := hz.E (ma.comp _) (fun p => (e p.1 p.2).z.trans (a p))
    let t := he.split (ma.comp _) a
    ⟨Packs.diag hc y x t.r,Packs.diag hc z y t.s⟩

lemma ESES.Tame.diag {e : ∀ i j, ESES (f i j) (g i j)}
    (he : ESES.Tame T h (fun p : Sigma J => u p.1) (fun p => e p.1 p.2))
    (hx : Wide.Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2))
    (hy : Wide.Tame T h (fun p : Sigma J => u p.1) (fun p => Y p.1 p.2))
    (hz : Wide.Tame T h (fun p : Sigma J => u p.1) (fun p => Z p.1 p.2)) :
    ESES.Tame T h u (fun i => ESES.diag P (e i)) :=
  fun _ _ r p =>
    let q (x : Sigma (J ∘ r)) : Sigma J := ⟨r x.1,x.2⟩
    let p' := p.comp (fun x : Sigma (J ∘ r) => x.1)
    (he q p').diag ((hc.comp r).mono p) (hx q p') (hy q p') (hz q p')

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
