module
public import OAI.NumberTheory.EllipticRank.Engine.Solution
public import OAI.NumberTheory.EllipticRank.Engine.Live

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

@[internal] def request (D : Board s) (g : Guard s) (r : Sensor a) (y x : Expr a) :
    Message s := ★(⟨D,g,some ⟨_,r,y,x⟩⟩)

theorem request_board (D : Board s) (g : Guard s) (r : Sensor a) (y x) :
    (request D g r y x).parents = D := by standardize; rfl

theorem request_job (D : Board s) (g : Guard s) (r : Sensor a) (y x) (f) :
    (request D g r y x).job f = plug f ▷ g ⊔ {see r 0 (plug f ⋆ₑ y-x)} := by
  standardize; rfl

/-- New owner tasked with delivering `x`. -/
def Card.mint (F : Card B a) (D : Board s) (r : Sensor a) (x : Expr a) (n : ℕˢ) :=
  (request D F.g r F.x x).birth n

@[legal] theorem Card.legal_mint : Legal (@Card.mint _ _ B) := by unfold mint; legal

namespace Market

/-- Witnessed membership in F at observation o: live substitution satisfying
the guard and locking the output to the given x. -/
def Hit (M : Market B) (o : Obs G) (r : Sensor a) (F : Card B a) (x : Expr a) :=
  ∃ u : Op s, M.Plays o u ∧ M.Silent o (u ▷ F.g) ∧ M.Silent o {see r 0 (u ⋆ₑ F.x - x)}

variable {F : Card B a}

namespace Valid

def tag (p : M.Valid o D) (hx : B.Good x) : Card B a :=
  ⟨D.jobs,x,p.ok,hx⟩

/-- Toll local criterion: can pay for minting. -/
theorem mint (p : M.Valid o D) (hr : B.sense r) (hx : B.Good x) (loc : x.On D.area)
    (z : o.Vanish (M.toll r (p.tag hx) F)) (n : ℕˢ) :
    M.Ready o (F.mint D r x n).socket ∧
    M.Silent o ((F.into (F.mint D r x n).socket).lock r x) := by
  let j := F.mint D r x n
  have par : j.parents = D := by unfold j; rw [Card.mint,Owner.parents_birth,request_board]
  have lvl : j.level = D.nextLevel := by simp [j,Card.mint,request_board]
  have job : j.job = (F.into j.socket).lock r x := by
    unfold j Card.mint
    rw [Owner.job_birth,request_job]; rfl
  have miss : j ∉ D := fun m => (Board.level_lt m).ne lvl
  have privateOn := (F.on_into j.socket).mono j.socket_in
  have v : M.Valid o j.cluster := by
    apply Valid.extend (by rw [par]; exact p)
    refine ⟨by rw [par]; exact p.closed,by rw [lvl,par]; exact fun _ => Board.level_lt,
      by rw [job]; exact (F.into _).ok_lock hr hx,?_,?_⟩
    · rw [job]
      exact (privateOn.mono (Owner.area_in j.self)).lock _
        (loc.mono (Board.area_mono (by unfold Owner.cluster; rw [par]; exact le_sup_left)))
    · rw [par,Owner.localJob,job, privateOn.cut_lock r (loc.mono (Board.area_miss miss)),M.full_into hr]
      have l : (p.tag hx).On D.area := ⟨p.place,loc⟩
      rw [M.toll_at hr _ _ (l.mono (Board.miss_socket miss))] at z
      exact z
  refine ⟨⟨_,v,Owner.socket_sub j.self⟩,_,v,.of_le v.ok ?_⟩
  exact job ▸ Board.le_jobs j.self

theorem toll_persist (p : M.Valid o D) (q : M.Valid o E) (l : D ≤ E)
    (hr : B.sense r) (hx : B.Good x) (loc : x.On D.area) (F : Card B a) :
    o.Vanish (M.toll r (q.tag hx) F - M.toll r (p.tag hx) F) := by
  obtain ⟨i,fresh⟩ := E.fresh
  have d : (p.tag hx).On D.area := ⟨p.place,loc⟩
  have e : (q.tag hx).On E.area := ⟨q.place,loc.mono (Board.area_mono l)⟩
  rw [M.toll_at hr _ _ (e.mono fresh),
    M.toll_at hr _ _ ((d.mono (Board.area_mono l)).mono fresh),sub_sub_sub_cancel_right]
  apply p.persist q l ((F.into i).ok_lock hr hx)
  intro j m n
  exact ((F.on_into i).mono (flip_compl (fun _ v => fresh (Owner.area_in m v)))).lock _
    (loc.mono (Board.area_miss n))

/-- Toll criterion for solvability. Forward by shear (`toll_free`), passing to a joint
board first via persistence. Backward by minting. -/
theorem hit_iff (p : M.Valid o D) (hr : B.sense r)
    (hx : B.Good x) (loc : x.On D.area) :
    M.Hit o r F x ↔ o.Vanish (M.toll r (p.tag hx) F) := by
  constructor
  · rintro ⟨u,⟨E,t,a⟩,g,e⟩
    have q := p.sup t
    have A : M.Action (D ⊔ E).area u := a.mono (Board.area_mono le_sup_right)
    have l : x.On (D ⊔ E).area := loc.mono (Board.area_mono le_sup_left)
    have z : o.Vanish (M.toll r (q.tag hx) F) := by
      obtain ⟨i,fresh⟩ := Board.fresh (D ⊔ E)
      have inside : (q.tag hx).On (D ⊔ E).area := ⟨q.place,l⟩
      exact toll_free (inside.mono fresh) (A.mono fresh)
        (g.knows q (A.on_load _)) (e.knows q (by simp [(A.inside F.x).sub l]))
    rtrop only [z,p.toll_persist q le_sup_left hr hx loc F]
  · intro z
    obtain ⟨f,h⟩ := p.mint hr hx loc z 0
    exact ⟨_,f.plays,h.fst,h.snd⟩

end Valid
