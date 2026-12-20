module
public import OAI.NumberTheory.EllipticRank.Rebase.SubTrace
public import OAI.NumberTheory.EllipticRank.Rebase.Mount

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

variable {S : X.Sub} {S' : X'.Sub}

/-- Tray and pour descend. -/
structure Ported (r : Trace X X') (s : Trace Y Y')
    (p : S.obj ⟶ₕ Y) (p' : S'.obj ⟶ₕ Y') : Prop where
  tray : r.down S = S'
  pour : Sends (r.on S S') s p p'

variable {p : S.obj ⟶ₕ Y} {p' : S'.obj ⟶ₕ Y'}

theorem Ported.mount
    {W W' : C.Obj} {w : Trace W W'} {T : Z.Sub} {T' : Z'.Sub}
    {q : T.obj ⟶ₕ W} {q' : T'.obj ⟶ₕ W'}
    (P : Ported r s p p') (Q : Ported t w q q')
    {f g f' g'} (F : Sends r t f f') (G : Sends s w g g')
    (h : Mounts f g p q) : Mounts f' g' p' q' := by
  apply Mounts.of_lift
  intro x'
  obtain ⟨x,m⟩ := P.pour.source.lift x'
  obtain ⟨z,i,j⟩ := h.lift x
  have u := F.sends (on_match.mp m)
  rw [← i] at u
  let z' := T'.inObj _ (Q.tray.le (u.down (T.inc_mem z)))
  refine ⟨z', by simp [z'], ?_⟩
  have v : Match (t.on T T') z z' := on_match.mpr (by simpa [z'])
  have a := Q.pour.sends v
  rw [j] at a
  exact G.target.eq a (G.sends (P.pour.sends m))

theorem Ported.drip_down (P : Ported r s p p') (h : Frames r L U)
    {D} (l : L ≤ D) (u : D ≤ U) :
    drip p' (r.down D) = s.down (drip p D) := by
  have n := h.on_frames P.tray
  have v : S'.inc.preimage (r.down D) = (r.on S S').down (S.inc.preimage D) := by
    ext x'
    obtain ⟨x,m⟩ := n.lift x'
    rw [Hom.mem_preimage,h.down_iff (on_match.mp m),n.down_iff m,
      sup_eq_left.mpr l,sup_eq_left.mpr (S.inc.preimage_mono l),
      Hom.mem_preimage]
  rw [drip,v,P.pour.image_down n (S.inc.preimage_mono u)]
  rfl

variable [C.Rolls]

theorem Match.roll {x : X.El o} {x'} (m : Match r x x') (d) :
    Match r (x.roll d) (x'.roll d) := by
  rw [Match,← El.pair_roll]
  exact r.roll_mem d m

namespace Frames
variable (h : Frames r L U)
include h

theorem roll_down {d} (u : U ⊓ X.rollIm d = U.roll d) :
    r.down (X.rollIm d) = X'.rollIm d := by
  ext x'
  rw [mem_down,mem_rollIm]
  constructor
  · rintro ⟨x,a,m⟩
    obtain ⟨y,b,rfl⟩ := Sub.mem_roll.mp (u.le (Sub.mem_inf.mpr ⟨h.upper m,a⟩))
    obtain ⟨_,n⟩ := h.post b
    exact ⟨_,h.eq (n.roll d) m⟩
  · rintro ⟨y',rfl⟩
    obtain ⟨_,m⟩ := h.lift y'
    exact ⟨_, mem_rollIm.mpr ⟨_,rfl⟩, m.roll d⟩

theorem free {B k m n} (x : X.Free B k) (l : L.Free B m) (u : U.Free B n) :
    X'.Free B (n - m) := by
  refine ⟨x.nonneg,fun d => ?_⟩
  change (X'.rollIm d).dim = _
  rw [← h.roll_down (u.inf_rollIm x d), h.dim_down,
    inf_comm, u.inf_rollIm x, inf_comm, l.inf_rollIm x,
    u.dim_roll,l.dim_roll,mul_sub]

theorem drip_ker {B k n} (w : Wrap p B)
    (x : X.Free (2*B) k) (u : U.Free (2*B) n)
    (e : r.down S = S') :
    (r.on S S').down p.ker = S'.obj.rollIm B := by
  rw [w.ker]
  exact (h.on_frames e).roll_down (by rw [← w.ker,w.ker_slice x u])

theorem drip_frames {B k n} (w : Wrap p B) (w' : Wrap p' B)
    (x : X.Free (2*B) k) (u : U.Free (2*B) n)
    (e : r.down S = S') :
    Frames ((r.on S S').off p p') (drip p L) (drip p U) ∧
      Ported r ((r.on S S').off p p') p p' := by
  have j := h.on_frames e
  have i := j.off_frames (by rw [w'.ker,h.drip_ker w x u e]) w'.onto
  exact ⟨i,e,j.toPartial,i.toPartial, fun m => off_match.mpr ⟨_,_,m,rfl,rfl⟩⟩

end Frames

theorem Ported.wrap {B k n} (P : Ported r s p p') (h : Frames r L U)
    (j : Frames s (drip p L) (drip p U))
    (w : Wrap p B) (x : X.Free (2*B) k) (u : U.Free (2*B) n) :
    Wrap p' B where
  onto := P.pour.surj (h.on_frames P.tray) j rfl
  swells := by
    rw [← h.roll_down (u.inf_rollIm x B)]
    exact (down_mono r w.swells).trans P.tray.le
  ker := (P.pour.ker (h.on_frames P.tray) j inf_le_right).trans (h.drip_ker w x u P.tray)

end OAI.NumberTheory.RankCircuits.Square
