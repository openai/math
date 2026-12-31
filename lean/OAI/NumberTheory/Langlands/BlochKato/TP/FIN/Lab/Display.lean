module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Unary
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Scope
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Torch
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel

/-!
# Stepped pair of dials

Turn three frequency index functions into a Scope over the Torch ring.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

section
variable {X : Type} [Raster X] {R ι κ : Type}

def distribute (F : Steps X (Matrix ι κ R)) : Matrix ι κ (Steps X R) :=
  Matrix.of fun i j => F.map (fun M => M i j)

variable [CommRing R]

lemma mat_st_ext {M N : Matrix ι κ (Steps X R)}
    (h : ∀ x, M.map (Steps.eval x) = N.map (Steps.eval x)) : M = N :=
  Matrix.ext fun i j => Steps.ext fun x => Matrix.ext_iff.mpr (h x) i j

lemma dvd_st {x y : Steps X R} (h : ∀ i, Steps.eval i x ∣ Steps.eval i y) :
    x ∣ y :=
  Steps.dvd_iff.mpr h

lemma mat_dvd_st {x : Steps X R} {A : Matrix ι κ (Steps X R)} {i j}
    (h : ∀ y, Steps.eval y x ∣ A.map (Steps.eval y) i j) :
    x ∣ A i j :=
  dvd_st h

lemma cop_st {x y : Steps X R} (h : ∀ i, IsCoprime (x i) (y i)) :
    IsCoprime x y := by
  choose! a b e using (show ∀ x y : R, IsCoprime x y → ∃ a b, a*x+b*y=1 from fun _ _ => id)
  exact ⟨x.map₂ y a,x.map₂ y b, Steps.ext fun i => e _ _ (h i)⟩
end

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kit p ι)

abbrev jumpFn (l u : IndexFn p) := l.map₂ u (Jq p)

def arc (l u : IndexFn p) : Dial ι (Torch p) where
  X := jumpFn l u
  up := distribute (l.map₂ u (Upq K))
  dn := distribute (l.map₂ u (Dnq K))
  D := distribute (l.map₂ u (Dq K))
  J := distribute (l.map₂ u (fun l u => (unary K l u).J))
  L := distribute (l.map₂ u (fun l u => (unary K l u).L))

variable {K} {l u : IndexFn p}

lemma arc_ok (b : K.Basic) (h : K.Decodes) (lu : ∀ i, l i ≤ u i) :
    (arc K l u).Ok K.w K.wtNat where
  up_dn := mat_st_ext fun i => by
    rw [Matrix.map_mul,mmap_smul,mmap_one]
    exact (unary_ok b h (lu i)).up_dn
  dn_up := mat_st_ext fun i => by
    rw [Matrix.map_mul,mmap_smul,mmap_one]
    exact (unary_ok b h (lu i)).dn_up
  DJ r c := mat_dvd_st fun i => by
    rw [mmap_sub,Matrix.map_mul,mmap_one]
    exact (unary_ok b h (lu i)).DJ r c
  JD r c := mat_dvd_st fun i => by
    rw [mmap_sub,Matrix.map_mul,mmap_one]
    exact (unary_ok b h (lu i)).JD r c
  forward r c := mat_dvd_st fun i => by
    rw [Matrix.map_mul]
    exact (unary_ok b h (lu i)).forward r c
  lift r c := mat_dvd_st fun i => by
    rw [mmap_sub,Matrix.map_mul,Matrix.map_mul,Matrix.diagonal_map (map_zero _)]
    exact (unary_ok b h (lu i)).lift r c

lemma arc_tate (t : K.Tate) (lu : ∀ i, l i ≤ u i) :
    (arc K l u).up = (arc K l u).X • 1 :=
  mat_st_ext fun i => by
    rw [mmap_smul,mmap_one]
    change Upq K (l i) (u i) = Jq p _ _ • 1
    rw [Upq,t.up (WithBot.coe_le_coe.mpr (lu i)),mmap_smul,mmap_one]

namespace Panel

variable (d : Panel p)

/-- Stepped dial pair. -/
def display (K : Kit p ι) : Scope ι (Torch p) where
  w := K.w
  e := K.wtNat
  k := short K
  z := Steps.constant (Zq p)
  low := arc K d.l d.u
  high := arc K d.u d.b

lemma good (b : K.Basic) (h : K.Decodes) : (d.display K).Good where
  low := arc_ok b h d.lu
  high := arc_ok b h d.ub
  short := short_le K
  eff := wtNat_le b
  xh := cop_st fun i => Jq_sep p (d.lu i) le_rfl (d.ub i)
  xz := cop_st fun i => Jq_z p (d.lu i)
  hz := cop_st fun i => Jq_z p (d.ub i)

lemma tate (t : K.Tate) : (d.display K).Tate where
  w := t.w
  k i := by change (K.wt i).toNat = _; rw [t.wt]; rfl
  up := arc_tate t d.lu
  hi := arc_tate t d.ub

lemma upos (x) : 0 < d.u x := (by decide : (0:ℤ) < 2).trans_le (d.pos x)

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
