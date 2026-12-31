module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatAux.SatDiagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore
public import OAI.NumberTheory.Langlands.RankUL.ULHom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SupportInter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ULApart
public import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap

/-!
# Saturation via diagonal playback
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter Topology
open scoped Pointwise

namespace SatAux

theorem map_op {S T : PP Mat} (F : S.Hom T) (o : PlayOp) (x y : Cut S) :
    (o.eval x y).map F = o.eval (x.map F) (y.map F) := by cases o <;> simp [PlayOp.eval]

section UL

variable {I : Type} {U : UFrame I} {S : I → Space} {T : Space}
  (Q : Space.UL U S T) {a : Mat}

abbrev double (S : I → Space) := PP.pi fun b : ZIdx × I => (S b.2).toPP

def cls (d : I → ZIdx) : (double S).Hom T :=
  Q.lift fun i => RawPP.proj _ (d i,i)

/-- A filter testing diagonal transfer and replay of each double array. -/
abbrev F : Filter ((I → ZIdx) × Playback T) :=
  play (ι := Cut (double S)) (diagonal thinU.f U)
    (fun x j => x.map (cls Q (fun _ => j)))
    (fun x d => x.map (cls Q d))

lemma ev_placed (e : Frame a) (p : ZIdx → ∀ i, (S i).pred a) :
    ∀ᶠ z in F Q, z.2.Plays (fun j => Cut.place e (Q.cls (p j)))
      (Cut.place e (Q.cls fun i => p (z.1 i) i)) := by
  let x : Cut (double S) := Cut.place e (fun b => p b.1 b.2)

  have h : ∀ᶠ z in F Q, z.2.Plays (fun j => x.map (cls Q fun _ => j))
      (x.map (cls Q z.1)) := ev_request _ _ x
  simp only [x, Cut.map_place] at h
  exact h

lemma ev_perm (e : Frame a) (p : ZIdx → ∀ i, (S i).pred a) (g : Sym) :
    ∀ᶠ z in F Q, z.2.Plays (fun j => g • Cut.place e (Q.cls (p j)))
      (g • Cut.place e (Q.cls fun i => p (z.1 i) i)) := by
  simp only [Cut.smul_place, ← Q.cls_smul]
  exact ev_placed Q _ _

lemma ev_len (p : ZIdx → ∀ i, (S i).pred a) :
    ∀ᶠ d in diagonal thinU.f U,
      Tendsto (fun j => T.len (Q.cls (p j))) thinU.f
        (𝓝 (T.len (Q.cls fun i => p (d i) i))) := by
  have hb : ∀ᶠ j in thinU.f, T.len (Q.cls (p j)) ∈ Set.Icc (T.len (⊥ : T.pred a)) (T.len (⊤ : T.pred a)) :=
    Eventually.of_forall fun _ => ⟨T.strict.mono bot_le,T.strict.mono le_top⟩
  obtain ⟨r,-,hr⟩ := isCompact_Icc.ultrafilter_le_nhds
    (thinU.ultra.map fun j => T.len (Q.cls (p j))) (le_principal_iff.mpr hb)
  have hr' : Tendsto (fun j => T.len (Q.cls (p j))) thinU.f (𝓝 r) := hr
  filter_upwards [ev_tendsto _ _ (fun j => Q.tendsto_len (p j)) hr'] with d hd
  exact tendsto_nhds_unique hd (Q.tendsto_len _) ▸ hr'

instance [U.CI] : (F Q).NeBot := by
  refine play_neBot _ _ _ ⊥ (fun _ => Cut.map_bot _) (fun _ => Cut.map_bot _)
    PlayOp.eval (fun _ _ _ _ => map_op ..) (fun _ _ _ _ => map_op ..) fun x => ?_

  obtain ⟨a,e,p,rfl⟩ := x.exists_place
  simp only [Cut.map_place, Cut.rk_place]
  exact ev_len Q (fun j i => p (j,i))

variable {f : ZIdx → Cut T}

lemma exists_placed (hf : Framed f) :
    ∃ (a : Mat) (e : Frame a) (p : ZIdx → ∀ i, (S i).pred a),
      f = fun j => Cut.place e (Q.cls (p j)) := by
  obtain ⟨a,e,q,rfl⟩ := hf.exists_place
  choose p hp using fun j => Q.surj (q j)
  exact ⟨a,e,p,funext fun j => congrArg _ (hp j).symm⟩

/-- Uniform support for every diagonal playback of a fixed double array. -/
lemma joint (e : Frame a) (p : ZIdx → ∀ i, (S i).pred a) :
    ∃ t, Local t ∧ ∀ d : I → ZIdx, Supports t (Cut.place e (Q.cls fun i => p (d i) i)) := by
  obtain ⟨s,hs,he⟩ := Frame.supported e
  choose t ht hp using fun j => RawSpace.exists_joint_support Q.small (p j)
  refine ⟨_, hs.union (Local.iUnion_countable ht), fun d g hg => ?_⟩
  rw [Cut.smul_place, he g (fun w h => hg w (.inl h)), ← Q.cls_smul]
  exact congrArg _ (congrArg _ (funext fun i => hp (d i) i g
    (fun w h => hg w (.inr (Set.mem_iUnion.mpr ⟨_, h⟩)))))

lemma ev_supported (hf : Framed f) {s} (hs : Local s) (h : ∀ j, Supports s (f j)) :
    ∀ᶠ z in F Q, ∃ x, z.2.Plays f x ∧ Supports s x := by
  obtain ⟨a,e,p,rfl⟩ := exists_placed Q hf
  obtain ⟨t,ht,hx⟩ := joint Q e p

  obtain ⟨g,hg,hgt⟩ := hs.exists_shake ht
  filter_upwards [ev_placed Q e p, ev_perm Q e p g] with z h₁ h₂
  exact ⟨_, h₁, (hx z.1).shake ht hgt (h₂.eq h₁ (.of_forall fun j => h j g hg))⟩

def playFilter [U.CI] : PlayFilter T where
  f := (F Q).map Prod.snd
  countable := inferInstance
  neBot := inferInstance
  ev_const x := by
    rw [eventually_map]
    obtain ⟨a,e,q,rfl⟩ := x.exists_place
    obtain ⟨p,rfl⟩ := Q.surj q
    exact ev_placed Q e (fun _ => p)
  ev_exists hf := by
    rw [eventually_map]
    obtain ⟨a,e,p,rfl⟩ := exists_placed Q hf
    exact (ev_placed Q e p).mono fun _ h => ⟨_,h⟩
  ev_supported hf hs h := eventually_map.mpr (ev_supported Q hf hs h)
  ev_smul := by
    intro g f hf
    rw [eventually_map]
    obtain ⟨a,e,p,rfl⟩ := exists_placed Q hf
    exact ((ev_placed Q e p).and (ev_perm Q e p g)).mono fun _ h => ⟨_,h⟩


theorem ul [U.CI] : GaugeSat T (Set.range Q.gauge) := by
  refine ⟨playFilter Q, ?_⟩
  rintro _ ⟨h,rfl⟩ f hf
  apply eventually_map.mpr
  obtain ⟨a,e,q,rfl⟩ := hf.exists_place
  choose p hp hp' using fun j => (Q.gauge_ul h).recover (q j)
  let L := limUnder thinU.f fun j => Q.gauge h (q j)
  have hL : Tendsto (fun j => Q.gauge h (q j)) thinU.f (𝓝 L) := by
    obtain ⟨r,-,hr⟩ := isCompact_univ.ultrafilter_le_nhds
      (thinU.ultra.map fun j => Q.gauge h (q j)) (by simp)
    exact tendsto_nhds_limUnder ⟨r,hr⟩
  have he : ∀ᶠ z in F Q, Tendsto (fun i => h i (p (z.1 i) i)) U.f (𝓝 L) :=
    of_base _ _ (ev_tendsto _ _ hp' hL)
  have hf := ev_placed Q e p
  simp only [hp] at hf
  filter_upwards [hf,he] with z hz htz
  refine ⟨_,hz, ?_⟩
  simp only [RawPP.Height.cut_place]
  exact (Q.gauge_ul h).le _ htz

end UL

section Const

variable {S T : Space} (E : S.NomEmb T)

lemma rk_map (x : Cut S) : (x.map E.toHom).rk = x.rk := by
  obtain ⟨a,e,p,rfl⟩ := x.exists_place
  rw [Cut.map_place, Cut.rk_place, Cut.rk_place, E.len_app]

lemma map_smul (g : Sym) (x : Cut S) : (g • x).map E.toHom = g • x.map E.toHom := by
  obtain ⟨a,e,p,rfl⟩ := x.exists_place
  rw [Cut.map_place, Cut.smul_place, Cut.smul_place, Cut.map_place, E.app_smul]

lemma map_inj : Function.Injective (Cut.map E.toHom) := by
  intro x y
  obtain ⟨a,e,p,q,rfl,rfl⟩ := x.exists_joint y
  simp only [Cut.map_place, Cut.place_inj]
  exact fun h => E.injective h

lemma map_supports {s} {x : Cut S} : Supports s (x.map E.toHom) ↔ Supports s x := by
  simp only [Supports, ← map_smul, (map_inj E).eq_iff]


def pull (p : Playback T) : Playback S where
  Plays f x := p.Plays (fun i => (f i).map E.toHom) (x.map E.toHom)
  bot := by simpa only [Cut.map_bot] using p.bot
  op o hx hy := by simpa only [map_op] using p.op o hx hy
  rk hx := by simpa only [rk_map] using p.rk hx

lemma sat_pull (F : PlayFilter T)
    (h : ∀ f : ZIdx → Cut S, Framed f → ∀ᶠ p in F.f,
      ∀ x, p.Plays (fun i => (f i).map E.toHom) x → ∃ y : Cut S, y.map E.toHom = x) :
    Sat S := by
  refine ⟨⟨F.f.map (pull E), inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩⟩

  · intro x
    exact eventually_map.mpr (F.ev_const (x.map E.toHom))
  · intro f hf
    rw [eventually_map]
    filter_upwards [F.ev_exists (hf.map E.toHom), h f hf] with p hx hp
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,rfl⟩ := hp x hx
    exact ⟨y,hx⟩
  · intro f s hf hs hs'
    rw [eventually_map]
    filter_upwards [F.ev_supported (hf.map E.toHom) hs (fun i => (map_supports E).mpr (hs' i)),
      h f hf] with p hx hp
    obtain ⟨x,hx,hs⟩ := hx
    obtain ⟨y,rfl⟩ := hp x hx
    exact ⟨y,hx,(map_supports E).mp hs⟩
  · intro g f hf
    rw [eventually_map]
    filter_upwards [F.ev_smul g (hf.map E.toHom), h f hf] with p hx hp
    obtain ⟨x,hx,hg⟩ := hx
    obtain ⟨y,rfl⟩ := hp x hx
    simp only [← map_smul] at hg
    exact ⟨y,hx,hg⟩

variable {H : Set S.Gauge}

lemma flat_map (x : Cut (S.const H).space) {h} (hh : h ∈ H) :
    h.cut (x.map (S.const H).emb.toHom) = 0 := by
  obtain ⟨a,e,p,rfl⟩ := x.exists_place
  rw [Cut.map_place,RawPP.Height.cut_place]
  exact Space.const_zero hh p

theorem sat_const (hs : GaugeSat S H) (hc : H.Countable) : Sat (S.const H).space := by
  let E := (S.const H).emb
  apply sat_pull E hs.play
  intro f hf
  have hf' := hf.map E.toHom
  filter_upwards [(eventually_countable_ball hc).mpr (fun h hh => hs.pays hh hf')] with p hp
  intro x hx
  obtain ⟨a,e,q,rfl⟩ := x.exists_place
  have hm : (S.const H).mem q := by
    intro h hh
    obtain ⟨y,hy,le⟩ := hp h hh
    rw [Playback.unique hy hx, RawPP.Height.cut_place] at le
    have hz (i) : h.cut ((f i).map E.toHom) = 0 := flat_map _ hh
    simp only [hz] at le
    rw [tendsto_const_nhds.limUnder_eq] at le
    exact le.antisymm zero_le
  obtain ⟨q,rfl⟩ := ((S.const H).exists_emb q).mpr hm
  exact ⟨_,Cut.map_place ..⟩

end Const

theorem prove_sat : SatTheory where
  of_ul := fun Q => ul Q
  of_const := sat_const

end SatAux

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
