module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Tune

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

abbrev Full (p : Concert) (V : C.Obj) := Cert V accuracy certRadius lanes p.menu

def exactSheet (c : Full p V) : Sheet p V :=
  fun v l => c.flag (play v) l

/-- Restrict output to key grid and round flags to score grid. -/
def printed (c : Full p V) : Sheet p V :=
  fun v l => (exactSheet c v l).round (grid G).ends

omit [Big G] in
@[legal] theorem legal_exactSheet (c : Full p V) : Legal (exactSheet c) := by unfold exactSheet; legal
@[legal] theorem legal_printed (c : Full p V) : Legal (printed c) := by unfold printed; legal

theorem printed_id (c : Full p V) :
    decode (encode (printed c)) = printed c := by
  refine id_decode (fun _ _ => Flag.round_on ..) ?_ (by legal)
  intro v l h
  unfold printed exactSheet
  rw [h,c.zero,(Flag.on_zero grid_zero).round]

omit [Big G] in
theorem relay_id (l : Track p) : relay 1 l = l := by standardize; rfl

omit [Big G] in
theorem exact_good (c : Full p V) {b g v w}
    (ok : permitted p.menu b g (play v) (play w)) (a) :
    (report (exactSheet c) b a g v w / V.dim).val =ₐ[accuracy.v] ideal b a v w := by
  unfold report hear exactSheet ideal
  rcases ok with ⟨rfl,rfl⟩ | ⟨e,k⟩
  · simp only [↓reduceIte,relay_id]
    exact c.law (play_mod v) (play_mod w) (by trop)
  · simp only [ite_eq_right e]
    apply show ∀ x, accuracy.Tiny x → x =ₐ[accuracy.v] 0 by intro _ _; trop
    rcases k with ⟨f,rfl,m⟩ | ⟨m,r,s,t⟩
    · rw [m]
      exact c.cov (play_mod w) f
    · rw [← r]
      rcases t with ⟨a,q⟩ | ⟨a,q⟩ <;> rw [a]
      · exact c.keep_pos s g m q
      · exact c.keep_neg s g m q

/-- Test guarantees survive, through accuracy. -/
theorem printed_good (c : Full p V) (pos : 0 < V.dim) {b g v w}
    (ok : permitted p.menu b g (play v) (play w)) (a) :
    (report (printed c) b a g v w / V.dim).val =ₐ[accuracy.v] ideal b a v w := by
  have h : (report (exactSheet c) b a g v w / V.dim).val =ₐ[accuracy.v]
      (report (printed c) b a g v w / V.dim).val :=
    shake_avg pos (fun _ => close_round (c.box ..)) (fun _ => close_round (c.box ..))
      (by unfold sound; rtrop) (by rtrop) _
  trop [exact_good c ok a]

theorem printed_charge (c : Full p V) (pos : 0 < V.dim) (b a g v w) :
    charge (printed c) b a g v w ≤ 0 := by
  unfold charge
  split
  next ok =>
    rw [sub_nonpos, ← div_le_one pos, mul_div_assoc,
      ← abs_of_pos pos, ← abs_div]
    unfold defect
    rw [sub_div,mul_div_cancel_right₀ _ pos.ne']
    rtrop [printed_good c pos ok a]
  cash

/-- Meet penalty with permitted emits. -/
theorem printed_lift (p : Concert) (P : Recipient C) (o : Output P) :
    ∃ (W : C.Obj) (ok : W.Sub → Prop) (u : Note p → W.Sub),
      P W ok ∧ Legal u ∧ (∀ j, ok (emit u j)) ∧ fine (decode u) ≤ 0 := by
  obtain ⟨W,ok,c,input,pos,issue⟩ :=
    o p.I (by trop [p.size]) p.menu (by trop [p.bound])
  refine ⟨W,ok,encode (printed c),input,by legal,fun j => ?_,?_⟩
  · rw [emit,printed_id,encode,printed,exactSheet]
    have lim (v l) : (c.flag v l).Within (grid G).lo (grid G).hi := by
      rw [mesh.lo,mesh.hi]; exact c.box ..
    rw [(lim _ _).cut_round]
    exact issue ..
  · rw [printed_id]
    exact fine_le (by legal) (fun _ => printed_charge c pos ..)
