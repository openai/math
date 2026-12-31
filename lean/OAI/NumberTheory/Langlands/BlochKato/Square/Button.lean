module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Wash
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GateDivisor
public import OAI.NumberTheory.Langlands.BlochKato.Actuator.Locality
public import OAI.NumberTheory.Langlands.Mark.Rename

/-!
# Circuit knobs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open Mark
open scoped Pointwise

variable {S T : Space}
variable (α : Actuator S) (c : Circuit)
variable {s : Set Wire}

/-- Same argument as in `Actuator.Locality`. -/
theorem moves_meet {c : Circuit} {t} (h : Moves s c) (k : Moves t c) : Moves (s ∩ t) c where
  off x w hw := by
    by_cases hs : w ∈ s
    · exact k.off x w (fun ht => hw ⟨hs,ht⟩)
    · exact h.off x w hs
  within {x y} e w hw := by
    obtain ⟨z,u,v⟩ := exists_agree s x y
    refine (h.within u.symm w hw.1).trans (k.within ?_ w hw.2)
    intro i hi
    by_cases hs : i ∈ s
    · exact (u i hs).trans (e i ⟨hs,hi⟩)
    · exact v i hs

theorem button_supported : Supported c := by
  obtain ⟨_,fs,h⟩ := c.exists_moves
  exact ⟨_,.of_finite fs,h.supports⟩

def button := user.act c

@[simp] theorem button_one : button 1 = 1 := by
  obtain ⟨g,h⟩ := user.exists_act_eq (button_supported 1)
  rw [button,h]; apply Circuit.ext; intro q; simp [Circuit.smul_apply]

theorem button_mul (d) : button (c*d) = button c * button d := by
  have h := user.act_map ((button_supported c).prod (button_supported d)) (fun p => p.1 * p.2)
    (fun g => by
      change g • c * g • d = _
      apply Circuit.ext; intro q
      simp [Circuit.smul_apply])
  rw [user.act_prod (button_supported c) (button_supported d)] at h
  exact h

theorem button_moves (h : Moves s c) : Moves (user '' s) (button c) := by
  obtain ⟨t,f,k⟩ := c.exists_moves
  have l := Local.of_finite (f.inter_of_right s)
  obtain ⟨g,e⟩ := user.exists_sym l
  rw [button,user.act_eq l (moves_meet h k).supports e]
  refine ((moves_meet h k).smul g).mono ?_
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.1,(e _ hw).symm⟩

theorem button_fresh : Moves (Set.range user) (button c) := by
  obtain ⟨_,_,h⟩ := c.exists_moves
  exact (button_moves _ h).mono (Set.image_subset_range ..)

theorem button_pkt (g : Sym) : pkt.mapSym g • button c = button c :=
  (button_fresh c).supports _ (by rintro _ ⟨w,rfl⟩; exact pkt_perm_user g w)

theorem button_smul (g : Sym) : button (g • c) = user.mapSym g • button c :=
  user.act_smul _ (button_supported c)

theorem mapSym_fix (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (w) (hw : w ∉ user '' s) : user.mapSym g • w = w := by
  by_cases h : w ∈ Set.range user
  · obtain ⟨x,rfl⟩ := h
    rw [WireEmbedding.mapSym_smul_apply,hg x (fun t => hw ⟨_,t,rfl⟩)]
  exact WireEmbedding.mapSym_smul_of_notMem _ _ _ h

theorem button_rename (l : Local s)
    (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (h : ∀ q : Config, g • q = c q) (q : Config) :
    user.mapSym g • q = button c q := by
  obtain ⟨a,e⟩ := user.exists_sym l
  have k : Moves s c := by rw [← funext h]; exact moves_smul hg
  have m : user.mapSym g * a = a * g := by
    suffices ∀ w : Wire, (user.mapSym g * a) • w = (a*g) • w from
      funext fun t => Equiv.ext fun k => congrArg Wire.copy (this ⟨t,k⟩)
    intro w
    rw [mul_smul,mul_smul]
    by_cases t : w ∈ s
    · have z : g • w ∈ s := by
        by_contra n
        have z : g • w = w := MulAction.injective g (hg _ n)
        rw [z] at n; exact n t
      rw [e w t,user.mapSym_smul_apply,e _ z]
    · rw [hg _ t,mapSym_fix g hg]
      rintro ⟨x,u,v⟩
      exact t ((MulAction.injective a) ((e x u).trans v) ▸ u)
  rw [button,user.act_eq l k.supports e,Circuit.smul_apply, ← h,
    ← mul_smul, ← m,mul_smul,smul_inv_smul]

theorem pulse_smul (g : Sym) (x : Cut S) :
    g • (x.map (α.act c)) = (g • x).map (α.act (g • c)) := by
  obtain ⟨_,_,_,rfl⟩ := x.exists_place
  rw [Cut.map_place,Cut.smul_place,Cut.smul_place,Cut.map_place,
    α.conj_act g c (g • c) (by intro q; simp [Circuit.smul_apply])]

theorem pulse_fix (l : Local s) {x : Cut S} (i : Supports s x) (m : Moves sᶜ c) :
    x.map (α.act c) = x := by
  obtain ⟨_,_,_,rfl,_,h⟩ := i.exists_place l
  rw [Cut.map_place,α.local_act l h c m]

theorem button_fix {x : Cut S} (i : Inside x) :
    x.map (α.act (button c)) = x := by
  obtain ⟨s,l,h⟩ := i
  refine pulse_fix α _ (l.image _) h ((button_fresh _).mono ?_)
  rintro _ ⟨v,rfl⟩ ⟨w,-,e⟩
  exact pkt_user _ _ e

theorem button_interval {I : Ivl S} (i : Inside I) : I.map (α.act (button c)) = I :=
  Ivl.ext (button_fix α c i.lo) (button_fix α c i.hi)

theorem pulse_rank (x : Cut S) : (x.map (α.act c)).rk = x.rk := by
  obtain ⟨_,_,_,rfl⟩ := x.exists_place
  rw [Cut.map_place,Cut.rk_place,Cut.rk_place,α.len_act]

def click : Knob S where
  run x := x.map (α.act (button c))
  fixed := button_fix α c
  comm g x := by rw [pulse_smul,button_pkt]
  run_gap x y := by rw [Cut.gap_def,Cut.gap_def, ← Cut.map_inf,pulse_rank,pulse_rank]
  image a x := Cut.map_image ..
  corect i j x y := by rw [Cut.map_corect,button_interval α c i,button_interval α c j]

theorem pulse_act (u : Pigment S) :
    (click α c).run (token u) = token (OrderDual.toDual (α.act c (OrderDual.ofDual u))) := by
  have h := user.act_map ((button_supported c).prod (pebble u).supported)
    (fun p => p.2.map (α.act p.1)) (fun g => (pulse_smul ..).symm)
  rw [user.act_prod (button_supported c) (pebble u).supported] at h
  refine h.symm.trans ?_
  simp [token,pebble,Cut.map_place]

theorem pulse_map (e : S.NomEmb T) (x : Cut S) :
    ((click α c).run x).map e.toHom = (click (α.map e) c).run (x.map e.toHom) := by
  obtain ⟨_,_,_,rfl⟩ := x.exists_place
  simp only [click,Cut.map_place]
  rw [Actuator.act_map]

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [Bench A]

def tap : Fronds A → Fronds A := (click α c).turn

theorem ev_tap (x : Fronds A) (i : Inside P) :
    ev (tap α c x) i = (ev x i).map (α.act (button c)) := rfl

@[simp] theorem tap_one (x : Fronds A) : tap α 1 x = x := by
  refine fronds_ext fun i => ?_
  rw [ev_tap,button_one]
  generalize ev x i = z
  obtain ⟨_,_,_,rfl⟩ := z.exists_place
  rw [Cut.map_place,α.act_one]

theorem tap_mul (d) (x : Fronds A) :
    tap α (c*d) x = tap α c (tap α d x) := by
  refine fronds_ext fun i => ?_
  rw [ev_tap,ev_tap,ev_tap,button_mul]
  generalize ev x i = z
  obtain ⟨_,_,_,rfl⟩ := z.exists_place
  rw [Cut.map_place,Cut.map_place,Cut.map_place,α.act_mul]

abbrev tapAction : MulAction Circuit (Fronds A) where
  smul c := tap α c
  one_smul := tap_one α
  mul_smul c := tap_mul α c

theorem smul_tap (g : Sym) (x : Fronds A) :
    g • tap α c x = tap α (g • c) (g • x) := by
  refine fronds_ext fun _ => ?_
  rw [ev_smul,ev_tap,ev_tap,ev_smul,pulse_smul,button_smul]

theorem tap_local (l : Local s) {x : Fronds A} (j : Supports s x) (m : Moves sᶜ c) :
    tap α c x = x := by
  refine fronds_ext fun {P} i => ?_
  rw [ev_tap]
  obtain ⟨t,k,p⟩ := i
  refine pulse_fix _ _ ((k.image _).union (l.image _)) (ev_support k l p j _) ((button_moves c m).mono ?_)
  rintro _ ⟨w,h,rfl⟩ (⟨v,-,e⟩ | ⟨v,hv,e⟩)
  · exact pkt_user _ _ e
  · exact h (user.injective e ▸ hv)

theorem tap_rename (a : α.Exact) (l : s.Finite) (m : ∀ w ∈ s, IsMarker w.tag)
    (g : Sym) (hg : ∀ w, w ∉ s → g • w = w)
    (h : ∀ q : Config, g • q = c q) (x : Fronds A) :
    g • x = tap α c x := by
  refine fronds_ext fun {P} i => ?_
  rw [ev_smul,ev_tap]
  obtain ⟨_,k,j⟩ := (i.box (A:=A)).hi
  have z := (j.zone (k.image _)).of_le (ev_has x i).2
  rw [z.smul_eq_map (by rintro _ ⟨_,_,rfl⟩; exact user_perm_pkt ..)]
  generalize ev x i = y
  obtain ⟨_,_,_,rfl⟩ := y.exists_place
  rw [Cut.map_place,Cut.map_place]
  congr 1
  exact a _ (l.image _) (by rintro _ ⟨w,u,rfl⟩; simpa using m w u)
    _ (mapSym_fix g hg) _ (button_rename c (.of_finite l) g hg h) _


end OAI.NumberTheory.Langlands.BlochKato.Square
