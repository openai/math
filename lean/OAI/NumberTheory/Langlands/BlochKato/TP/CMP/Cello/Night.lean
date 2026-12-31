module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Oil
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Peel

/-!
# Grid readings by charge
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Scope

variable {D : Deck} {A : Pack D} {I J : Finset ℕ}

abbrev Grid (A : Pack D) (I : Finset ℕ) := Set (Query A I)

variable {G H : Grid A I} {p q : Query A I} {z : WithTop ℝ}

namespace Pack

def sheet (A : Pack D) (I : Finset ℕ) (G : Grid A I) :=
  A.oil.canvas I A.r G

lemma sheet_full : A.sheet I G ≤ Area.full I := A.oil.canvas_full

lemma sheet_mono (sub : G ⊆ H) : A.sheet I G ≤ A.sheet I H := A.oil.canvas_mono sub

lemma sheet_dot {hr : A.r ∈ I} (h : q ∈ G) :
    (fan hr q.wind).area ≤ A.sheet I G := A.oil.dot_canvas h

lemma sheet_inter (lo : IsLowerSet G) (lo' : IsLowerSet H) :
    A.sheet I G ⊓ A.sheet I H = A.sheet I (G ∩ H) :=
  A.oil.canvas_inter lo lo'

lemma sheet_proj {K : Grid A J} (ij : I ⊆ J) (hr : A.r ∈ I)
    (sub : ∀ q ∈ K, q.project I ∈ G) :
    A.sheet J K ≤ A.sheet I G :=
  A.oil.canvas_le ((null_anti ij).trans A.oil.null_canvas)
    (fun _ q h => (Fan.area_mono (fan_next ij (hr:=hr) (Query.thin_proj (A:=A) q I))).trans
      (sheet_dot (sub q h)))

end Pack

namespace Run

variable {E : Point} {X : Sys E.R Area} (c : Run X D)

include c in
lemma loose_sheet (fi : I ⊆ D.base) (fin : G.Finite) (lo : IsLowerSet G) :
    Loose X I (A.sheet I G) :=
  c.loose_canvas fi (fun _ => c.wind_tight _) fin lo

def depth (z : WithTop ℝ) (q : Query A I) := A.read c.toll z q.charge

/-- The vanishing kernel for one query, trivial if root absent. -/
def quiet (z : WithTop ℝ) (q : Query A I) : Submodule E.R (ambient X I) :=
  ⨅ hr : A.r ∈ I, c.ky hr q.wind (c.depth z q)

/-- The vanishing kernel for a grid. -/
def night (A : Pack D) (I : Finset ℕ) (z : WithTop ℝ) (G : Grid A I) :=
  vanishOn (c.quiet z) G

variable {hr : A.r ∈ I} {x : ambient X I}

lemma mem_night :
    x ∈ c.night A I z G ↔ ∀ (hr : A.r ∈ I), ∀ q ∈ G,
      x ∈ c.ky hr q.wind (c.depth z q) := by
  constructor
  · intro hx h q hq
    have k : x ∈ c.quiet z q := hx q hq
    rw [quiet,Submodule.mem_iInf] at k
    exact k h
  · intro hx q hq
    rw [quiet,Submodule.mem_iInf]
    exact fun h => hx h q hq

lemma night_top : c.night A I ⊤ G = zeroOn X I (A.sheet I G) := by
  ext x
  erw [Pack.sheet,c.vanish_canvas]
  exact c.mem_night

lemma quiet_top (q : Query A I) : c.quiet ⊤ q ≤ c.quiet z q :=
  iInf_mono (fun _ => Scope.of_top)

lemma earlier {z' : WithTop ℝ} (sub : G ⊆ H) (le : z ≤ z') :
    c.night A I z' H ≤ c.night A I z G :=
  fun _ hx => c.mem_night.mpr (fun h q hq =>
    c.clear.anti_ky (c.wind_tight q) (A.read_mono q.charge le)
      (c.mem_night.mp hx h q (sub hq)))

lemma of_sheet : zeroOn X I (A.sheet I G) ≤ c.night A I z G :=
  c.night_top ▸ c.earlier (G:=G) .rfl le_top

lemma night_proj {K : Grid A J} (ij : I ⊆ J) (hr : A.r ∈ I)
    (sub : ∀ q ∈ K, q.project I ∈ G) (hx : x ∈ c.night A I z G) :
    rp X ij x ∈ c.night A J z K :=
  c.mem_night.mpr (fun _ q hq => c.clear.ky_rp ij (c.wind_tight _) (c.wind_tight _)
    (q.thin_proj I) (c.clear.anti_ky (c.wind_tight _) (A.read_anti c.nonneg z (q.charge_project ij))
      (c.mem_night.mp hx hr _ (sub q hq))))

lemma end_night (hi : I.Nonempty) :
    ConeEnd E (fun z x => x ∈ c.night A I z G) := by
  simp only [c.mem_night]
  have st := c.stone I hi
  refine ConeEnd.all st fun hr => ConeEnd.all st fun q => ConeEnd.all st fun _ => ?_
  have k := c.clear.end_ky (hr:=hr) st (c.wind_tight q)
  refine ⟨st,fun z => k.compact _, fun le _ hx => k.weak (A.read_mono _ le) hx, ?_⟩
  intro x hx
  refine k.last fun d => ?_
  obtain ⟨z,hz⟩ := A.read_cofinal (toll:=c.toll) q.charge d
  exact k.weak hz (hx z)

/-- Quantitative requirements at one measured query. -/
structure Meter (z : WithTop ℝ) (q : Query A I) : Prop where
  small : I ⊆ D.base
  neutral : z ≠ ⊤ → q.Neutral
  high : ↑(D.threshold c.toll) ≤ z

namespace Meter

variable {c}

lemma depth_high (m : c.Meter z q) : ↑c.toll ≤ c.depth z q :=
  A.read_ge c.nonneg m.high (fun h => (m.neutral h).charge m.small)

lemma neutral' (m : c.Meter z q) (h : c.depth z q ≠ ⊤) : q.Neutral :=
  m.neutral (fun e => h (by rw [e]; rfl))

lemma paid (m : c.Meter z q) (F) (h : c.depth z q ≠ ⊤) :
    c.a.Good I A.r q.wind ∧ c.a.Good I A.r (q.paper F) :=
  ⟨c.wind_paid m.small (m.neutral' h), c.paper_paid m.small (m.neutral' h)⟩

lemma paired (m : c.Meter z q) (F) (h : c.depth z q ≠ ⊤) :
    c.a.Paired I A.r q.wind (q.paper F) :=
  ⟨(m.paid F h).1,(m.paid F h).2, Query.thinner⟩

private lemma pred {i : ℕ} {t : ℝ} (m : c.Meter (↑t) q)
    (hi : i ∈ I.erase A.r)
    (hx : ∀ (p : Query A I), p ≤ q → p i < q i → x ∈ c.ky hr p.wind (c.depth t p)) :
    x ∈ c.ky hr (A.oil.ink (Box.pred q i)) (c.depth t q) := by
  have hn := m.neutral (by simp)
  by_cases he : (q i).s = 0
  · have fr (a : Node D) (ha : a < q i) : a.s = 0 :=
      Nat.eq_zero_of_le_zero ((Node.s_mono ha.le).trans he.le)
    refine c.chain_hear hi (c.wind_tight q)
      (fun a b ha hb => Node.free_total (fr a ha) (fr b hb))
      (fun (p : Query A I) hp => ?_)
    obtain ⟨le,k⟩ := (Box.pred_contains hi).mp hp
    exact c.clear.anti_ky (c.wind_tight p)
      (A.read_anti c.nonneg t (Query.charge_mono le)) (hx p le k)
  let d := A.rd c.toll t q.charge
  have size := hn.size (Box.pred_le (i:=i)) m.small
  refine c.closed_hear (Box.pred_closed q i)
    (fun _ le => c.ink_paid m.small hn (le.trans Box.pred_le))
    (d:=d) (e:=d + D.reserve c.toll) (WithTop.coe_le_coe.mp m.depth_high)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right size c.nonneg))
    (fun (p : Query A I) hp => ?_)
  obtain ⟨le,k⟩ := (Box.pred_contains hi).mp hp
  suffices e : ↑(d + D.reserve c.toll) ≤ c.depth t p
    from c.clear.anti_ky (c.wind_tight p) e (hx p le k)
  rw [WithTop.coe_add]
  exact A.read_step c.nonneg t (Query.charge_strict le hi k he)

variable {F : Set ℕ}

lemma dark (m : c.Meter z q) (lo : IsLowerSet G) (f : Fringe G q F) :
    c.night A I z G ≤ c.dark hr q.wind (q.paper F) (c.depth z q) := by
  cases z with
  | top =>
    rw [c.night_top]
    change _ ≤ c.dark _ _ _ ⊤
    erw [c.dark_top, Query.wind, Query.paper, ← A.oil.fringe_wall lo f]
    exact zeroOn_down inf_le_left
  | coe t =>
    intro x hx
    refine Scope.mem_dark.mpr (fun i hi => ?_)
    by_cases hf : i ∈ F
    · erw [Query.wind,Query.paper, ← A.oil.pred_taper hi hf]
      exact m.pred hi (fun p le k => c.mem_night.mp hx hr p
        ((f p le).mpr ⟨i,hi,hf,k⟩))
    · exact c.clear.ky_zero ((c.wind_tight q).of Query.thinner.taper_le) hi
        (by rw [taper_self,Query.paper,A.oil.paper_not hf])

lemma lift_dark (m : c.Meter z q) (fin : G.Finite) (lo : IsLowerSet G) (f : Fringe G q F)
    (hx : x ∈ c.dark hr q.wind (q.paper F) (c.depth z q)) :
    ∃ y ∈ c.night A I ⊤ G, y - x ∈ c.ky hr q.wind (c.depth z q) := by
  rw [c.night_top]
  refine c.shadow m.small (c.wind_tight q) Query.thinner ?_ ?_ (m.paid F) m.depth_high x hx
  · exact (inf_comm ..).le.trans (A.oil.fringe_wall lo f).le
  · -- union canvas at enlarged lower set
    have fi : (Set.Iic q).Finite := (Box.rect q).corners.finite_toSet.subset
      (fun _ le => Box.mem_corners.mpr (Box.rect_contains.mpr le))
    change Loose X I (A.oil.dot hr q ⊔ A.oil.canvas I A.r G)
    erw [← A.oil.canvas_Iic, ← A.oil.canvas_union]
    exact c.loose_sheet m.small (fi.union fin) ((isLowerSet_Iic q).union lo)

end Meter

/-- A finite grid vanishing problem with zeros on an initial set
can be lifted to vanish there at **full** depth. -/
lemma lift_night (fin : H.Finite) (lo : IsLowerSet H)
    (meter : ∀ q ∈ H, c.Meter z q)
    (loG : IsLowerSet G) (sub : G ⊆ H)
    (hx : x ∈ c.night A I z G) :
    ∃ y ∈ zeroOn X I (A.sheet I G), x - y ∈ c.night A I z H := by
  rw [← c.night_top]
  by_cases hr : A.r ∈ I
  · refine (Segments.whole loG sub).peel_lift fin (c.quiet z) (c.quiet ⊤)
      (fun p _ => c.quiet_top p) ?_ x hx
    intro T p h x hx
    have m := meter p h.mem
    have lt := h.old.lower lo
    obtain ⟨y,hy,e⟩ := m.lift_dark (hr:=hr) (fin.subset h.old.sub) lt (h.fringe lo)
      (m.dark lt (h.fringe lo) hx)
    refine ⟨y,hy,?_⟩
    rw [quiet,Submodule.mem_iInf, ← neg_sub y]
    exact fun _ => Submodule.neg_mem _ e
  exact ⟨0,Submodule.zero_mem _,c.mem_night.mpr (fun h => (hr h).elim)⟩

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
