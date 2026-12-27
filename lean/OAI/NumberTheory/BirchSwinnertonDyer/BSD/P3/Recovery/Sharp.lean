module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Strike
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Tone


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {C : Context} {B : Block C} {D : Sheet C} {M : FAb}
variable {I : Type} {V : I → Place ℚ} {S : Horizon} {F E : Level}
variable {see : Sees (.glob S) F} {w : Window} {s : Short (.glob S) w} {γ : F.G}
variable {i j : B.J}

/-- Section on a coarse arc, with fine-contact equations. -/
structure Meets (f : F ≤ E) (ij : i ≠ j) (g : M ⟶ M)
    (c : I → E.G → Thread D M)
    (x : ∀ v i, Val D (B.vertex (n:=.laur (V v)) i) M)
    (z : Val D (B.arc i j see γ s) M) : Prop where
  reg : Regular z
  piece (v : I) (η : E.G) (h : Level.restr f η = γ) :
    step (to_piece f h) (send (Node.toLaur S (V v)) z) =
      tap _ (c v η) + coeff g (step (tip ij) (x v j)) - step (ltoe ..) (x v i)

lemma Meets.compat {f : F ≤ E} {ij : i ≠ j} {g : M ⟶ M}
    {c : I → E.G → Thread D M}
    {x : ∀ v i, Val D (B.vertex (n:=.laur (V v)) i) M}
    {w' : Window} {s' : Short (.glob S) w'}
    {z : Val D (B.arc i j see γ s) M} {z' : Val D (B.arc i j see γ s') M}
    (hz : Meets f ij g c x z) (hz' : Meets f ij g c x z') (v : I) (le : w' ≤ w) :
    step (trim le) z = z' := by
  apply send_injective (Node.toLaur S (V v))
  apply piece_ext ij f
  intro η h
  have t : B.localArc (v:=V v) i j η w ≤ B.localArc i j η w' := trim le
  rw [← step_send, step_step,
    ← step_step _ (to_piece f h) t,hz.piece v η h,hz'.piece v η h,map_sub,map_add,
    step_tap, ← coeff_step,step_step,step_step]

private lemma thread {f : F ≤ E} {ij : i ≠ j} {g : M ⟶ M}
    {c : I → E.G → Thread D M}
    {x : ∀ v i, Val D (B.vertex (n:=.laur (V v)) i) M}
    {y : Thread D M}
    (hz : Meets f ij g c x (tap (B.arc i j see γ s) y))
    (v : I) (η : E.G) (h : Level.restr f η = γ) :
    step (ltoe j η w) (x v i) =
      tap _ (c v η - y) + coeff g (step (tip ij) (x v j)) := by
  have e := hz.piece v η h
  rw [send_tap,step_tap] at e
  rw [map_sub,sub_add_eq_add_sub, e, sub_sub_cancel]

variable {v : Place ℚ}

lemma deep_vertex (v : Place ℚ) (i : B.J) (y : Thread D M) :
    Deep 0 (tap (B.vertex (n:=.laur v) i) y) :=
  deep_of_spot Classical.ofNonempty (fun w => deep_spot_tap w i y)

lemma dye_id (y : Thread D M) : dye (𝟙 M) y = y := by
  change pap (D.W.map (𝟙 _)) y = y
  rw [D.W.map_id,pap_id]

lemma dye_dye (y : Thread D M) {N P} (f : M ⟶ N) (g : N ⟶ P) :
    dye g (dye f y) = dye (f ≫ g) y := by
  unfold dye
  rw [← pap_comp,← Functor.map_comp]; rfl

variable {T : Book C} {L : ℝ}

/-- The recovery input, in explicit source coordinates. -/
structure Strikes
    (witness : Sees (.glob S) F) (le : L ≤ Node.reach S)
    (f : F ≤ E) (ρ : F.G → (M ⟶ M))
    {v₀ : I} (q₀ : Cell E (V v₀))
    (x : ∀ v i, T ⟶ Pro.const.obj (Vert (B:=B) D (V v) i M))
    (c : El T → I → E.G → Thread D M) : Prop where
  deep t v i : Deep 0 (a:=B.vertex i) (ap (x v i) t)
  blank t i : Blank q₀ (i:=i) (ap (x v₀ i) t)
  one t v : c t v 1 = 0
  arc t {i j : B.J} (ij : i ≠ j) γ {w} (s : Span L w) :
    ∃ z : Val D (B.arc i j witness γ (s.reached le)) M,
      Meets (V:=V) f ij (ρ γ) (c t) (fun v i => ap (x v i) t) z

variable {le : L ≤ Node.reach S} {f : F ≤ E} {ρ : F.G → (M ⟶ M)}
    {v₀ : I} {q₀ : Cell E (V v₀)}
    {x : ∀ v i, T ⟶ Pro.const.obj (Vert (B:=B) D (V v) i M)}
    {c : El T → I → E.G → Thread D M}

private lemma Strikes.piece (h : Strikes see le f ρ q₀ x c) (tone : Tone C F L)
    (co : Pro.const.essImage T) (t : El T) (ij : i ≠ j) (γ : F.G) :
    ∃ r, ∀ v η, Level.restr f η = γ → ∀ w b,
      Blank (turn η w) (ap (x v j) t - tap (B.vertex j) b) →
      spot w (ap (x v i) t) = spot w (tap (B.vertex i) (c t v η - r + dye (ρ γ) b)) := by
  obtain ⟨δ,d,lt,k⟩ := tone
  choose z hz using fun u w => h.arc u ij γ (w:=w)
  let ray u : Ray D M i j see γ le :=
    { val := fun s => z u _ s
      reg := fun s => (hz u _ s).reg
      compat := fun g s => (hz u _ s).compat (hz u _ _) v₀ g }
  choose r hr using fun u => k ij (ray u)
  refine ⟨r t, ?_⟩
  intro v η eq w b hb
  refine contact d ij η (ρ γ) co (x v i) (x v j) (fun u => c u v η - r u)
    (fun u => h.deep _ _ _) ?_ w t b hb
  intro u p s
  have m := hz u p (s.mono lt)
  have hit := hr u s
  change tap _ _ = z _ _ _ at hit
  rw [← hit] at m
  exact thread m v η eq

private lemma Strikes.unison (h : Strikes see le f ρ q₀ x c) (tone : Tone C F L)
    (co : Pro.const.essImage T) (one : ρ 1 = 𝟙 M) (t : El T) (ij : i ≠ j) (v : I)
    (w : Cell E (V v)) (b : Thread D M)
    (hb : Blank w (ap (x v j) t - tap (B.vertex j) b)) :
    spot w (ap (x v i) t) = spot w (tap (B.vertex i) b) := by
  obtain ⟨r,p⟩ := h.piece tone co t ij 1
  have e := p v₀ 1 (map_one _) q₀ 0 (by rw [turn_one,map_zero,sub_zero]; exact h.blank t j)
  rw [h.one,map_zero,zero_sub,add_zero] at e
  have hr : r = 0 := by
    refine neg_eq_zero.mp (blank_tap q₀ i _ ?_)
    rw [Blank, ← e]
    exact h.blank t i
  have eq := p v 1 (map_one _) w b
  rw [turn_one,h.one,hr,sub_zero,zero_add,one,dye_id] at eq
  exact eq hb

/-- One common wire for each cell. -/
private lemma Strikes.unison_wire (h : Strikes see le f ρ q₀ x c) (tone : Tone C F L)
    (co : Pro.const.essImage T) (one : ρ 1 = 𝟙 M) (v : I) (w : Cell E (V v)) :
    ∃ y : T ⟶ Wire D M, ∀ t i, spot w (ap (x v i) t) = spot w (tap (B.vertex i) (ap y t)) := by
  obtain ⟨i⟩ := B.nonempty
  obtain ⟨j,ij,_⟩ := B.fresh i i
  obtain ⟨y,hy⟩ := blank_map w (x v j) (fun t => h.deep _ _ _)
  refine ⟨y,fun t k => ?_⟩
  have hit := h.unison tone co one t ij v w _ (hy _)
  obtain rfl|ne := eq_or_ne k i
  · exact hit
  exact h.unison tone co one t ne v w _ (Blank.of_spot (by rw [map_sub,hit,sub_self]))

/-- Short-edge recovery. -/
theorem Strikes.recover (h : Strikes see le f ρ q₀ x c) (tone : Tone C F L)
    (co : Pro.const.essImage T) (one : ρ 1 = 𝟙 M) :
    ∃ y : ∀ v, Cell E (V v) → (T ⟶ Wire D M),
      y v₀ q₀ = 0 ∧
      (∀ t v w i, spot w (ap (x v i) t) = spot w (tap (B.vertex i) (ap (y v w) t))) ∧
      ∀ t, ∃ r : F.G → Thread D M,
        ∀ v w η γ, Level.restr f η = γ →
          r γ = c t v η + dye (ρ γ) (ap (y v (turn η w)) t) - ap (y v w) t := by
  choose y hit using h.unison_wire tone co one
  obtain ⟨i⟩ := B.nonempty
  obtain ⟨j,ij,_⟩ := B.fresh i i
  refine ⟨y,?_,fun t v w => hit v w t,?_⟩
  · refine ap_ext fun t => ?_
    rw [ap_zero]
    refine blank_tap q₀ i _ ?_
    rw [Blank,← hit]
    exact h.blank t i
  · intro t
    choose r hr using h.piece tone co t ij
    refine ⟨r, ?_⟩
    intro v w η γ e
    have b v w i : Blank w (ap (x v i) t - tap (B.vertex i) (ap (y v w) t)) :=
      Blank.of_spot (by rw [map_sub,hit,sub_self])
    have u := hr γ v η e w _ (b ..)
    rw [sub_add_eq_add_sub] at u
    refine eq_sub_of_add_eq (by
      have k := (b v w i).uniq (Blank.of_spot ((map_sub _ _ _).trans (sub_eq_zero.mpr u)))
      rw [k,add_sub_cancel])

lemma recovered_cocycle
    {r : F.G → Thread D M} {y : Cell E v → Thread D M} {c : E.G → Thread D M}
    (mul : ∀ γ η, ρ η ≫ ρ γ = ρ (η * γ))
    (hc : ∀ κ η, c (κ * η) = c η + dye (ρ (Level.restr f η)) (c κ))
    (hr : ∀ w η, r (Level.restr f η) =
      c η + dye (ρ (Level.restr f η)) (y (turn η w)) - y w)
    (w : Cell E v) (γ ζ : F.G) :
    r (ζ * γ) = r γ + dye (ρ γ) (r ζ) := by
  obtain ⟨η,rfl⟩ := Level.surjective_restr f γ
  obtain ⟨κ,rfl⟩ := Level.surjective_restr f ζ
  rw [← map_mul,hr w (κ * η),hr w η,hr (turn η w) κ,map_sub,map_add,dye_dye,
    mul,turn_mul,map_mul,hc]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
