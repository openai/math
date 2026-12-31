module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Stereo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Lens

/-!
The four-face quotient ("binary obstruction").
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble

variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F] [Clear E F]
variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  {t : Weight} {e : Chair} {B C D S T : Box P} {k : ℕ}
  {W : Box P → Pebble E A} {f : A →ₗ[E.R] F}

def Thin (e : Chair) (D B : Box P) :=
  ∃ k ∈ e.list, ∃ s, bank s (B k) ≤ bank s (D k)

def cavity (W : Box P → Pebble E A) (e : Chair) (D : Box P) : Lens E A :=
  Lens.ofP W (Thin e D)

def Kills (W : Box P → Pebble E A) (f : A →ₗ[E.R] F) (e : Chair) (D S : Box P) :=
  ∀ {B}, Out e B S → Thin e D B → send f (W B) = ⊥

theorem thin_mono (le : D ≤ T) (h : Thin e D B) : Thin e T B := by
  obtain ⟨k,hk,s,w⟩ := h
  exact ⟨k,hk,s,w.trans (monoBank _ (le k))⟩

theorem thin_face (hk : k ∈ e.list) {s} : Thin e D (face B k (D k) s) :=
  ⟨k,hk,s,(face_edge ..).le⟩

theorem cavity_mono (le : D ≤ T) : (cavity W e D).den ≤ (cavity W e T).den :=
  Lens.mono (fun _ => thin_mono le)

theorem cavity_dead (h : Thin e D B) : send (cavity W e D).proj (W B) = ⊥ :=
  Lens.dead_of h

theorem cavity_kills : Kills W (cavity W e D).proj e D S := fun _ => cavity_dead

variable [Clear E A] [IsOrderedAddMonoid P] [Flowing P]

namespace Rect

variable (h : Rect t W)
include h

theorem reduce (kills : Kills W f e D S) (hk : k ∈ e.list) (out : Out e B S)
    {q} (w : Wide t k (D k) q) : send f (W B) ≤ send f (W (put B k q)) := by
  let C := put B k (B k ⊔ q)
  have dead (s) : send f (W (face C k (D k) s)) = ⊥ :=
    kills ((out_put hk).trans ((out_put hk).trans out)) (thin_face hk)
  refine (send_mono f (h.mono (show B ≤ C from le_put le_rfl le_sup_left))).trans ?_
  have l : q ≤ C k := (put_at B k _).symm ▸ le_sup_right
  rw [← h.face_span w l, faces, send_sup, send_sup, dead, dead, sup_bot_eq, sup_bot_eq]
  exact le_of_eq (by unfold C; rw [put_put])

theorem onto (kills : Kills W f e D S)
    (wide : Wide2 t e D T) (out : Out e T S) (old : Out e B S) :
    send f (W B) ≤ send f (W T) := by
  have l := (h.reduce kills e.hi old (wide _ e.hi)).trans
    (h.reduce kills e.hj ((out_put e.hi).trans old) (wide _ e.hj))
  exact (pack_repr (old.trans out.symm)) ▸ l

def four (W : Box P → Pebble E A) (e : Chair) (D T : Box P) :=
  faces W T e.i (D e.i) ⊔ faces W T e.j (D e.j)

theorem four_disjoint (beat : Beat2 t e D B) (bt : B ≤ T) :
    Disjoint (W B) (four W e D T) := by
  let U := put T e.i (B e.i)
  let x := faces W T e.i (D e.i)
  have bu : B ≤ U := le_put bt le_rfl
  have bj := beat _ e.hj
  have sj (s) :
      Shows x (W U) (W (face T e.j (D e.j) s)) (W (face U e.j (D e.j) s)) := by
    unfold U
    rw [← face_put e.ne.symm]
    exact h.showsFace (beat _ e.hi) (face_le (bj.le.trans (bt _)))
      (by rw [face_away e.ne.symm]; exact bt _)
  have sj' := ((sj false).sup (sj true)).add_den
  intro z zb zf
  rw [four, sup_comm] at zf
  have zu := zb.trans (h.mono bu)
  have low : z ≤ faces W U e.j (D e.j) :=
    (le_inf zf zu).trans sj'.read.le
  exact h.apart_faces bu bj.mild zb low

omit [Flowing P] in
theorem four_mono (le : B ≤ T) : four W e D B ≤ four W e D T :=
  sup_le_sup (h.faces_mono le le_rfl) (h.faces_mono le le_rfl)

omit [Flowing P] in
theorem four_self (thin : Thin e D B) : W B ≤ four W e D B := by
  obtain ⟨k,hk,s,w⟩ := thin
  apply (h.mono (le_face le_rfl w)).trans
  rcases Chair.cases hk with rfl|rfl
  · exact (intoFaces s).trans le_sup_left
  · exact (intoFaces s).trans le_sup_right

omit [Flowing P] in
private theorem four_mem {a} (ha : a ∈ (cavity W e D).raw) :
    ∃ T, a ∈ (four W e D T).sub := by
  apply Submodule.iSup_induction (fun j : {B // Thin e D B} => (W j.1).sub)
    (motive := fun a => ∃ T, a ∈ (four W e D T).sub) ha
  · exact fun i _ m => ⟨_, (sub_le.mpr (h.four_self i.property)) m⟩
  · exact ⟨D,Submodule.zero_mem _⟩
  · rintro b c ⟨T,a⟩ ⟨U,d⟩
    exact ⟨T⊔U,Submodule.add_mem _ ((sub_le.mpr (h.four_mono le_sup_left)) a)
      ((sub_le.mpr (h.four_mono le_sup_right)) d)⟩

theorem cavity_inj_beat (beat : Beat2 t e D B) :
    Set.InjOn (cavity W e D).proj (W B).sub := by
  rw [← shade_ker_eq_bot, Lens.ker,Lens.den,shade_close,shade_eq_bot]
  apply bot_unique
  rintro a ⟨ab,ac⟩
  obtain ⟨T,at'⟩ := h.four_mem ac
  have r : a ∈ (W B ⊓ four W e D (B ⊔ T)).sub :=
    ⟨ab, (sub_le.mpr (h.four_mono le_sup_right)) at'⟩
  rwa [disjoint_iff.mp (h.four_disjoint beat le_sup_left)] at r

theorem cavity_inj (m : Mild2 t e D B) : Set.InjOn (cavity W e D).proj (W B).sub := by
  obtain ⟨T,b,_,l⟩ := m.heart
  exact (h.cavity_inj_beat b).mono (sub_le.mpr (h.mono l))

theorem same_image (kills : Kills W f e D S)
    (wb : Wide2 t e D B) (wt : Wide2 t e D T) (ob : Out e B S) (ot : Out e T S) :
    send f (W B) = send f (W T) :=
  le_antisymm (h.onto kills wt ot ob) (h.onto kills wb ob ot)

theorem cavity_area (low : Low t e D)
    (wide : Wide2 t e D T) (out : Out e T S) :
    rk (send (cavity W e D).proj (W T)) = area t e D S := by
  obtain ⟨B,b,ob⟩ := low.heart S
  rw [h.same_image cavity_kills wide b.wide out ob,
    (send_rk_eq ..).mpr (h.cavity_inj_beat b), h.len,b.vol ob]

private theorem turn_kernel (m : Mild2 t e D B)
    (beat : Beat2 t e D T) (le : B ≤ T) (hk : k ∈ e.list) (s) :
    shade (cavity W e (turn D B k s)).den (W T) = W (face T k (B k) s) := by
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · apply sub_le.mp
    rw [sub_shade]
    refine le_inf (h.mono (face_le (le k))) ((Lens.mem ?_).trans (E.le_close _))
    exact ⟨k,hk,s,by rw [turn,put_at,shiftOn_here,face_edge]⟩
  · have r := send_rk (cavity W e (turn D B k s)).proj (W T)
    rw [Lens.ker, h.cavity_area (m.turn_low k s) (beat.wide.turn m le k s) Out.refl, h.len] at r
    rw [h.len, add_left_cancel (r.trans (beat.vol_turn m hk s).symm)]

private theorem recoverBeat (m : Mild2 t e D B)
    (beat : Beat2 t e D T) (le : B ≤ T) (out : Out e T B)
    {a} (ha : a ∈ (W T).sub)
    (v : ∀ k ∈ e.list, ∀ s, a ∈ (cavity W e (turn D B k s)).den) :
    a ∈ (W B).sub := by
  have f (k) (hk : k ∈ e.list) (s) : a ∈ (W (face T k (B k) s)).sub := by
    rw [← h.turn_kernel m beat le hk s]
    exact ⟨ha, (E.le_close _) (v k hk s)⟩
  -- simultaneous constraints
  have get (k) (hk : k ∈ e.list) :
      ∃ C, a ∈ (W C).sub ∧ C ≤ T ∧ C k ≤ B k := by
    let x := face T k (B k)
    refine ⟨x false ⊓ x true, ?_, inf_le_left.trans (face_le (le k)), ?_⟩
    · rw [← h.meet]; exact ⟨f k hk _,f k hk _⟩
    · exact bank_order false
        ((monoBank _ (show (x false ⊓ x true) k ≤ x false k from inf_le_left)).trans
          (face_edge ..).le)
        ((monoBank _ (show (x false ⊓ x true) k ≤ x true k from inf_le_right)).trans
          (face_edge ..).le)
  obtain ⟨X,ax,l,x⟩ := get _ e.hi
  obtain ⟨Y,ay,_,y⟩ := get _ e.hj
  have t : X ⊓ Y ≤ B := by
    intro k
    change X k ⊓ Y k ≤ _
    by_cases hk : k ∈ e.list
    · rcases Chair.cases hk with rfl|rfl
      · exact inf_le_left.trans x
      exact inf_le_right.trans y
    exact inf_le_left.trans ((l k).trans (out k hk).le)
  apply (sub_le.mpr (h.mono t))
  rw [← h.meet]; exact ⟨ax,ay⟩

/-- A fixed spectator-stage element which satisfies the kernel predicates
is congruent modulo cavity to a unique B-section. -/
theorem recover (m : Mild2 t e D B) (out : Out e S B) {a}
    (ha : a ∈ (W S).sub)
    (v : ∀ k ∈ e.list, ∀ s, a ∈ (cavity W e (turn D B k s)).den) :
    ∃ b ∈ (W B).sub, a - b ∈ (cavity W e D).den := by
  obtain ⟨T,beat,ot,le⟩ := m.heart
  obtain ⟨b,hb,eq⟩ := (sub_le.mpr (h.onto cavity_kills beat.wide ot out)) ⟨a,ha,rfl⟩
  have low : a - b ∈ (cavity W e D).den := by
    rw [← Lens.ker,LinearMap.mem_ker,map_sub,eq,sub_self]
  refine ⟨b, h.recoverBeat m beat le ot hb (fun k hk s => ?_), low⟩
  rw [← sub_sub_cancel a b]
  exact Submodule.sub_mem _ (v k hk s) (cavity_mono (m.turn_le hk s) low)

end Rect

omit [Clear E A] [IsOrderedAddMonoid P] [Flowing P] in
theorem turn_dead (hk : k ∈ e.list) (s) : (W B).sub ≤ (cavity W e (turn D B k s)).den :=
  Lens.mem (P := Thin e _) ⟨k,hk,s,by rw [turn,put_at,shiftOn_here]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
