module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Tone

/-! # Solving an interpolation request on the ambient page space -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


/-- Request to isolate a given jet from a finite set of other jets. -/
structure Orders where
  x : Q
  a : Intpt
  S : Finset Intpt
  ne : a ∉ S
  t : ℝ
  l : ℝ
  ht : 0 ≤ t
  hl : 0 ≤ l

namespace Orders

variable (r : Orders)

def total := r.t + r.S.card*r.l

theorem fits : r.t ≤ r.total :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) r.hl)

theorem nonneg : 0 ≤ r.total := r.ht.trans r.fits

def due : Pin := r.total • manyFare r.a r.S

variable (D : Desk) {G : Coef}

/-- Conditions for the requested solution: low and with the other gaps. -/
def target : AddSubgroup (D.Folio G) :=
  D.initial r.x r.total ⊓ ⨅ b ∈ r.S, D.finalGap (stamp r.x b) r.l

/-- The gap for measurement of the input. -/
abbrev tail := D.finalGap (G := G) (stamp r.x r.a) r.t

variable {D} {v : D.Folio G}

theorem mem :
    v ∈ r.target D ↔ v ∈ D.initial r.x r.total ∧
      ∀ b ∈ r.S, v ∈ D.finalGap (stamp r.x b) r.l := by
  simp only [target, AddSubgroup.mem_inf, AddSubgroup.mem_iInf]

theorem unique (h : v ∈ r.target D) (k : v ∈ r.tail D) : v = 0 := by
  classical
  have hb (b) (hb : b ∈ r.S) : b ≠ r.a := ne_of_mem_of_not_mem hb r.ne
  refine Subtype.ext (joint_gap (insert r.a r.S) (fun b => if b = r.a then r.t else r.l)
    ?_ ?_ (show v.val ∈ D.early r.x r.total from h.1) (D.hall_late _ v.prop) ?_)
  · intro _ _
    split
    · exact r.ht
    · exact r.hl
  · rw [Finset.sum_insert r.ne]
    rw [Finset.sum_congr rfl (g := fun _ => r.l) (fun b be => ite_eq_right (hb b be))]
    simp [total]
  · rw [Finset.forall_mem_insert,ite_eq_left rfl]
    exact ⟨k,fun b be => by rw [ite_eq_right (hb b be)]; exact (r.mem.mp h).2 b be⟩

end Orders

variable (D : Desk)

/-- Aperture and primitive unary promises. -/
class Supply [D.Cursor] : Prop where
  width (x) : D.ref x = aperture x.2
  read (x a s) :
    Tone x.1 (D.seek (stamp x a) s) ((readFee a * D.ref x) • Pin.H)
  cut (x s) : Tone x.1 (D.cut x s) 0
  find (r : Orders) {G : Coef} {c} {v : D.Folio G}
      (hc : D.Frame r.x r.total c) (hv : v ∈ D.sheet c) :
    ∃ u ∈ r.target D, v-u ∈ r.tail D ∧ u ∈ D.sheet (c+D.fare r.x.1 r.due)

namespace Orders

variable [D.Cursor] [D.Supply] {G : Coef} (r : Orders)

theorem port : Port (r.target D (G := G)) (r.tail D) where
  unique := r.unique
  write v := by
    let p := stamp r.x r.a
    obtain ⟨c,hc,hv⟩ := get_frame (D.initial_mono r.x r.fits (D.seek_initial p r.t v))
    obtain ⟨u,h,g,_⟩ := Supply.find r hc hv
    exact ⟨u,h,by simpa using (r.tail D).add_mem (D.seek_final p r.t v) g⟩

/-- Interpolating projector. -/
def solve : D.Pool := fun _ => (r.port D).proj

theorem target_solve (v : D.Folio G) : r.solve D G v ∈ r.target D :=
  (r.port D).left v

theorem tail_solve (v : D.Folio G) : v - r.solve D G v ∈ r.tail D :=
  (r.port D).right v

theorem foot : Foot {r.x} (r.solve D) := by
  intro _ _ f hf
  refine (r.port D).map (r.port D) f (fun v h => ?_)
    (fun _ => hf.final (.stamp' (Set.mem_singleton _) _))
  rw [r.mem] at h ⊢
  exact ⟨hf.initial rfl h.1,fun _ hb => hf.final (.stamp' (Set.mem_singleton _) _) (h.2 _ hb)⟩

variable {D} {v : D.Folio G}

theorem solve_fix : r.solve D G v = v ↔ v ∈ r.target D :=
  (r.port D).fix

theorem solve_after_seek :
    r.solve D G (D.seek (stamp r.x r.a) r.t G v) = r.solve D G v :=
  ((r.port D).eq.mpr (D.seek_final _ _ v)).symm

theorem seek_after_solve :
    D.seek (stamp r.x r.a) r.t G (r.solve D G v) = D.seek (stamp r.x r.a) r.t G v :=
  (seek_eq.mpr (r.tail_solve D v)).symm

theorem in_frame {c} (hc : D.Frame r.x r.total c) (hv : v ∈ D.sheet c) :
    r.solve D G v ∈ D.sheet (c + D.fare r.x.1 r.due) := by
  obtain ⟨_,h,g,k⟩ := Supply.find r hc hv
  rwa [solve, (r.port D).spec h g]

theorem small_sheet {c} (hc : D.Bound c) (hw : r.total ≤ D.ref r.x)
    (hv : v ∈ D.sheet c) (hx : v ∈ D.initial r.x r.total) :
    r.solve D G v ∈ D.sheet (c+D.fare r.x.1 r.due) := by
  refine D.sheet_mono (add_le_add ?_ le_rfl)
    (r.in_frame (hc.dry.fit _ _) (sheet_fit hv hx))
  rw [fit,(hc.frame _).roof]
  exact add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hw) (D.top_nonneg _))

/-- Total fee for decoding after reading the measured jet. -/
def fee := (readFee r.a * aperture r.x.2) • Pin.H + r.due

variable (D)

theorem tone (hw : r.total ≤ aperture r.x.2) : Tone r.x.1 (r.solve D) r.fee := by
  intro G c v hc hv
  rw [fee,map_add,← add_assoc,← r.solve_after_seek]
  rw [← Supply.width (D := D) r.x] at hw ⊢
  exact r.small_sheet (hc.add (by rfl)) hw (Supply.read _ _ _ hc hv)
    (D.initial_mono r.x r.fits (D.seek_initial ..))

theorem mark (hw : r.total ≤ aperture r.x.2) : Mark r.x.1 (r.solve D) r.fee :=
  ⟨r.tone D hw,_,Set.finite_singleton _,by simp,r.foot D⟩

end Orders

/-- Singleton-order request to interpolate a jet in a frequency band.
Used for put (a=1) and for reconstruction from reading such a band. -/
def place (x : Q) {a : Intpt} (ha : a ≠ 0) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) : Orders :=
  ⟨x,a,{0},by simpa using ha,t,l,ht,hl⟩

namespace place

variable (x : Q) {a : Intpt} (ha : a ≠ 0) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t)

@[simp] theorem total : (place x ha hl ht).total = l+t := by simp [Orders.total,place,add_comm]

theorem fee : (place x ha hl ht).fee =
    (readFee a * aperture x.2) • Pin.H +
      (l+t) • (pairFare a 0 + readFee 0 • Pin.H) := by
  rw [Orders.fee,Orders.due,total]
  simp [place,manyFare]

variable [D.Cursor] {G : Coef}

theorem target_strip {v : D.Folio G} :
    v ∈ (place x ha hl ht).target D ↔ D.strip x l (l+t) G v = v := by
  have hlt := le_add_of_nonneg_right (a := l) ht
  rw [Orders.mem,total]
  simp only [place,Finset.mem_singleton,forall_eq]
  constructor
  · rintro ⟨hx,hy⟩; exact strip_fix hy hx
  · intro h; rw [← h]; exact ⟨strip_initial hlt,strip_final hlt⟩

variable [D.Supply]

theorem strip_solve (v : D.Folio G) :
    D.strip x l (l+t) G ((place x ha hl ht).solve D G v) =
      (place x ha hl ht).solve D G v :=
  (target_strip D x ha hl ht).mp (Orders.target_solve ..)

theorem solve_strip (v : D.Folio G) :
    (place x ha hl ht).solve D G (D.strip x l (l+t) G v) = D.strip x l (l+t) G v :=
  (Orders.solve_fix _).mpr ((target_strip D x ha hl ht).mpr
    (strip_fix (strip_final (le_add_of_nonneg_right ht))
      (strip_initial (le_add_of_nonneg_right ht))))

end place
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
