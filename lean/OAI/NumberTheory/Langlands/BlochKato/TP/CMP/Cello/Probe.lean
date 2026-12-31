module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Change
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Stage.Schedule
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Recover

/-!
# Compatible families and recovery through depth
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Function

variable {E : Point}

lemma SQ.common {M : Type} [AddCommGroup M] [Module E.R M] (st : E.Stone M)
    (q : ℕ → SQ E.R M) (le : ∀ n, q (n+1) ≤ q n)
    (cn : ∀ n, E.Compact ((q n).num : Set M)) (cd : ∀ n, E.Compact ((q n).den : Set M))
    (z : ∀ n, (q n).ob) (hz : ∀ n, SQ.incl (le n) (z (n+1)) = z n) :
    ∃ x, ∀ n, x ∈ (q n).num ∧ (q n).cls x = z n := by
  have smaller {m n} (l : m ≤ n) {x}
      (h : x ∈ (q n).num ∧ (q n).cls x = z n) : x ∈ (q m).num ∧ (q m).cls x = z m := by
    induction n, l using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      exact ih ⟨(le n).1 h.1,by rw [← incl_cls (le n) h.1,h.2,hz]⟩
  choose y hy using fun n => (q n).exists_cls (z n)
  let A (n : ℕ) := {p : M × (ℕ → M) | ∀ i ≤ n,
    p.1 ∈ (q i).num ∧ p.1 - p.2 i ∈ (q i).den}
  have s : E.Stone (ℕ → M) := .pi (fun _ => st)
  have a : Antitone A := fun _ _ l _ h i e => h i (e.trans l)
  have compact n : E.Compact (A n) := by
    simp only [A, Set.ofPred_forall]
    refine (st.prod s).iInter (fun i => (st.prod s).iInter (fun _ => ?_))
    let f := LinearMap.fst E.R M (ℕ → M)
    exact (st.prod s).inter
      ((st.prod s).preimage st (E.equivar_linearMap f) (cn i))
      ((st.prod s).preimage st (E.equivar_linearMap
        (f - (LinearMap.proj i).comp (LinearMap.snd ..))) (cd i))
  have im : y ∈ Prod.snd '' ⋂ n, A n := by
    rw [(st.prod s).image_iInter s Point.equivar_snd a.directed_ge compact]
    refine Set.mem_iInter.mpr fun n => ⟨(y n,y),fun i l => ?_,rfl⟩
    obtain ⟨g,e⟩ := smaller l (hy n)
    exact ⟨g,((q i).cls_eq g (hy i).1).mp (e.trans (hy i).2.symm)⟩
  obtain ⟨p,hp,e⟩ := im
  refine ⟨p.1,fun n => ?_⟩
  obtain ⟨g,h⟩ := Set.mem_iInter.mp hp n n le_rfl
  rw [e] at h
  exact ⟨g,(((q n).cls_eq g (hy n).1).mpr h).trans (hy n).2⟩

variable {X : Sys E.R Area} {D : Deck} {c : Run X D}
variable {S T : Stage D c.toll}

lemma Stage.Route.cover {P} {n} (h : Route P Seat.Flood S T n)
    (i : Tab D) : Surjective ((c.fade h.le).app i) := by
  induction h with
  | nil =>
    rw [c.fade_self]
    exact fun y => ⟨y,rfl⟩
  | step h _ o f ih =>
    rw [c.fade_comp o.le h.le]
    exact ih.comp ((Tide.one o f).cover i)

namespace Run

variable (c)

/-- Low-degree constancy for standard short paths. -/
structure Calm : Prop where
  flood {S T : Stage D c.toll} {n} (h : Stage.Route Stage.Fixed Seat.Flood S T n) :
    Board.Same (c.fade h.le)
  tie {S T : Stage D c.toll} {n} (h : Stage.Route Stage.Fixed Seat.Tie S T n) :
    Board.Same (c.fade h.le)

include c in
lemma stone_verse (i : Tab D) : E.Stone (Verse X D i.face) :=
  .pi (fun _ => c.stone _ i.ok.1)

lemma chorus_compact (S : Stage D c.toll) (i : Tab D) :
    E.Compact (c.chorus S i.face : Set (Verse X D i.face)) := by
  have s := c.stone_verse i
  change E.Compact {x : Verse X D i.face | Talk S x}
  simp only [Talk,Echo,Set.ofPred_forall,Stage.spot,Seat.bed,← c.night_top]
  exact s.iInter fun A => s.iInter fun B => s.iInter fun _ =>
    s.preimage (c.stone _ i.ok.1) (by
      intro m x
      change m • x A - m • x B = m • (x A - x B)
      rw [smul_sub]) ((c.end_night i.ok.1).compact ⊤)

lemma rest_compact (S : Stage D c.toll) (i : Tab D) :
    E.Compact (c.rest S i.face : Set (Verse X D i.face)) := by
  have s := c.stone_verse i
  change E.Compact {x : Verse X D i.face | Silent S x}
  simp only [Silent,Set.ofPred_forall]
  exact s.iInter fun A =>
    s.preimage (c.stone _ i.ok.1) (fun _ _ => rfl) ((c.end_night i.ok.1).compact _)

lemma simultaneous (U : ℕ → Stage D c.toll) (le : ∀ n, U n ≤ U (n+1)) (i : Tab D)
    (z : ∀ n, (c.concert (U n)).val i)
    (hz : ∀ n, (c.fade (le n)).app i (z (n+1)) = z n) :
    ∃ x, ∀ n, Talk (U n) x ∧ (c.part (U n) i).cls x = z n :=
  SQ.common (c.stone_verse i) (fun n => c.part (U n) i)
    (fun n => c.part_anti (le n) i)
    (fun n => c.chorus_compact (U n) i)
    (fun n => c.rest_compact (U n) i) z hz

abbrev probe := Stage.probe D c.toll
abbrev tall := Stage.grow D c.toll .thin
abbrev wide := Stage.grow D c.toll .wide

lemma ascend (n) : c.probe n ≤ c.tall 0 := Stage.probe_le_grow D _ n

lemma probe_sep (i : Tab D) (x : Verse X D i.face) (h : ∀ n, Silent (c.probe n) x) :
    Silent (c.tall 0) x := by
  intro A
  refine (c.end_night i.ok.1).last (fun d => ?_)
  obtain ⟨n,le⟩ := Stage.boost_cofinal zero_lt_one (D.threshold c.toll) d
  exact (c.end_night i.ok.1).weak (WithTop.coe_le_coe.mpr le) (h n A)

lemma same_probe (calm : c.Calm) : Board.Same (c.fade (c.ascend 0)) := by
  have f := Stage.probe_route D c.toll
  refine Board.recover (fun n => c.fade (c.ascend n)) (fun n => c.fade (f n).le)
    (fun _ => Sys.Hom.id _) (fun n => (c.fade_comp _ _).symm) ?_ ?_
    (fun n => (f n).cover) (fun n => calm.flood (f n)) Board.Same.self
  · intro i z h
    obtain ⟨x,hx,rfl⟩ := (c.part (c.tall 0) i).exists_cls z
    rw [SQ.cls_eq_zero _ hx]
    refine c.probe_sep i x (fun n => ?_)
    have := h n
    rw [c.fade_cls _ hx] at this
    exact ((c.part _ i).cls_eq_zero (Talk.earlier hx (c.ascend n))).mp this
  · intro i z hz
    obtain ⟨x,hx⟩ := c.simultaneous c.probe (fun n => (f n).le) i z hz
    have t : Talk (c.tall 0) x := fun A B l => (hx 0).1 A B l
    exact ⟨_,fun n => (c.fade_cls (c.ascend n) t).trans (hx n).2⟩

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
