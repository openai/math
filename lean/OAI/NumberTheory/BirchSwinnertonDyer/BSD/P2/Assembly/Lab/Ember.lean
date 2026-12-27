module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Assembly.Lab.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectator
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P2.Assembly
open Primary SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι}
    {r : Option Level → ℝ}

namespace Lab
open _root_.CategoryTheory CategoryTheory Subobject _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Collision
variable (l : Lab p r)

def marker (R : Register p) (m : Marker p.P) : Score R.L :=
  (R.canvas.mark p.P p.a (p.W • Pole.H) m).map _ R.world.isMap

lemma marker_pin (R : Register p) {A : Pole}
    (h : 0 < A) (hl : A.Valid R.F) :
    marker R (.pin A) = R.depth A := by
  ext t : 1
  rw [marker,Score.level_map,Canvas.mark,pinScore_level (valH _) hl h,
    R.depth_level h hl.2, Register.cut,World.cut_pin _ _ _ (hl.smul _).1]
  rfl

def index : Marker family → Marker p.P :=
  Marker.map (fun _ => l.j) (fun _ => l.line)

def lineScore (n) (m : Marker family) := marker (l.reg n) (l.index m)

lemma line_split (n) (e : Collision.Expr) : (e.eval (l.lineScore n)).Split :=
  (Register.Native.eval _ (fun _ => ⟨_,rfl⟩) e).split

lemma line_rec (e : Collision.Expr) (he : ∀ m ∈ e.vars, JetOnly m) :
    l.tr.Rec (fun n => e.eval (l.lineScore n)) := by
  induction e with
  | atom m =>
    have hm := he m (by simp)
    cases m
    · exact hm.elim
    · exact l.jet ..
  | const => exact .const ..
  | shift _ _ ih => exact (ih he).shift _
  | scale _ _ ih => exact (ih he).scale _
  | inf _ _ ih jh =>
    exact (ih (fun m hm => he m (by simp [hm]))).inf (jh (fun m hm => he m (by simp [hm])))
  | add e f ih jh =>
    exact (ih (fun m hm => he m (by simp [hm]))).add
      (jh (fun m hm => he m (by simp [hm])))
      (.of_forall (fun n => l.line_split n (e.add f)))

variable [∀ i, (p.P i).IsArith]

lemma size_marker (R : Register p) (e : Term (Marker p.P))
    (he : ∀ m ∈ e.vars, m.AtLevel R.F) (a) :
    size ((e.eval (marker R)).level a) = reference p.u p.P p.a p.W e a := by
  unfold marker
  rw [← e.map_eval _ _ _ (fmap_inf _) (fmap_sup _),Score.level_map,
    R.world.lenPres.size_fmap, Canvas.size_eval _ (valH _) he,
    div_self p.vol_pos.ne',one_mul]
  simp

lemma line_rank {n} (e : Collision.Expr)
    (he : ∀ m ∈ e.vars, (l.index m).AtLevel (l.reg n).F) (a) :
    size ((e.eval (l.lineScore n)).level a) =
      reference p.u family (fun _ => p.a l.j) p.W e a := by
  rw [← reference_rename (Q := p.P) (fun _ => l.j) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => l.line) (fun _ => rfl) (fun _ => inferInstance) p.a_pos]
  refine Eq.trans ?_ (size_marker (l.reg n) (e.rename l.index) ?_ a)
  · rw [Term.eval_rename]; rfl
  · intro m hm
    obtain ⟨k,hk,rfl⟩ := (Term.mem_vars_rename ..).mp hm
    exact he k hk

lemma line_le {n} {e d : Collision.Expr} {a b}
    (he : ∀ m ∈ e.vars, (l.index m).AtLevel (l.reg n).F)
    (hd : ∀ m ∈ d.vars, (l.index m).AtLevel (l.reg n).F)
    (h : LevelLe p.u (p.a l.j) p.W e a d b) :
    (e.eval (l.lineScore n)).level a ≤ (d.eval (l.lineScore n)).level b := by
  unfold LevelLe at h
  rw [← l.line_rank _ he, ← l.line_rank (n := n)] at h
  · apply inf_eq_left.mp
    apply eq_of_le_of_size_eq inf_le_left
    simpa [sub_sub_cancel] using h
  · intro m hm
    simp only [Term.mem_vars_inf, Term.vars_shift] at hm
    exact hm.elim (he m) (hd m)

lemma arch_pin (F : Level) (v : IPlace F) :
    l.tr.Rec (fun n => (l.reg n).depth (Cell.place F (.infinite v)).pole) := by
  let A := (Cell.place F (.infinite v)).pole
  have ha : 0 < A := Cell.pole_pos _
  refine .of_approx (l.uniform_depth ha) (l.split_depth ha) fun ε hε => ?_
  obtain ⟨e,he,h⟩ := approx_pin (W := p.W) (p.a_pos l.j) F v hε
  specialize h p.u p.W p.W_pos le_rfl
  refine ⟨_,l.line_rec e he,?_⟩
  filter_upwards [l.growsPole A, eventually_all.mpr
    (fun m : e.vars => l.growsMarker (l.index m))] with n hn hn'
  let P : Collision.Expr := .atom (.pin A)
  have hp : ∀ m ∈ P.vars, (l.index m).AtLevel (l.reg n).F := by
    intro m hm
    have : m = .pin A := by simpa [P] using hm
    subst m
    exact fun _ => hn
  have eq : P.eval (l.lineScore n) = (l.reg n).depth A :=
    marker_pin _ ha ⟨Cell.isPin_place _ _,hn⟩
  rw [← eq]
  constructor
  · intro t
    rw [Score.level_shift]
    simpa using l.line_le hp (fun m hm => hn' ⟨m,hm⟩) (h (t-ε)).1
  · exact fun t => l.line_le (fun m hm => hn' ⟨m,hm⟩) hp (h t).2

lemma cell (c : Cell) : l.tr.Rec (fun n => (l.reg n).depth c.pole) := by
  cases c with
  | place F w =>
    cases w with
    | infinite v => exact l.arch_pin F v
    | finite v =>
      simpa [Route.target,Sector.pole] using l.finite_pin (.single F v 1)
  | time x => exact l.anchor (by simp) (Cell.pole_pos _)

variable {A : Pole}

public lemma ember (h : 0 < A) : l.tr.Rec (fun n => (l.reg n).depth A) := by
  obtain ⟨z,hz,eq⟩ := l.stencil le_rfl h l.tr.Rec
    (fun _ hf _ hg => hf.inf hg) (fun c _ u v => ((l.cell c).shift u).scale v)
  refine hz.congr ?_
  filter_upwards [eq,l.growsPole A] with n he hl
  ext t : 1
  rw [Register.depth_level _ h hl]
  simpa [Register.cut_zero] using he t

public lemma cut_lever (h : 0 ≤ A) :
    l.tr.Lever (fun n => (l.reg n).cut A) (l.sheet.cut A) := by
  rcases h.eq_or_lt with rfl|h
  · simp_rw [Register.cut_zero, l.sheet_zero]
    exact .top _
  simpa [sheet, h.ne'] using l.lever_depth h (l.ember h) 1

public lemma cut_pair (h : 0 ≤ A) :
    l.tr.Pair (fun n => (l.reg n).cut A) (l.sheet.cut A) :=
  (l.cut_lever h).pair

public lemma jet_pair (i x a) :
    l.tr.Pair (fun n => ((l.reg n).jet i x).level a) (l.sheet.jet i x a) := by
  refine ((l.jet i x).lever (.of_forall fun _ => Register.jet_split _ _ _)
    (reference p.u p.P p.a p.W (.atom (.jet i x))) ?_ (.of_forall fun _ => rfl)).pair
  filter_upwards [l.growsMarker (.jet i x)] with n hn t
  exact size_marker (l.reg n) (.atom (.jet i x)) (by simpa) t

end Lab
end BSD.P2.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
